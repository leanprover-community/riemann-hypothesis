import Lean

/-!
# Compare elaborated declarations

Build the same module in both worktrees with the same Lean toolchain, then run
`lake env lean --run scripts/CompareDecls.lean BEFORE.olean AFTER.olean`.
Use object files from trusted builds. For Lean modules, keep each `.olean` alongside
its `.olean.server` and `.olean.private`.

The comparison reports added or removed names, changes in declaration kind or type,
and changes in definition bodies, including private definitions. It ignores theorem
proof bodies and compares expressions up to alpha equivalence. Compiler-generated
hoisted proof theorems (`_proof_N`) are not reported as standalone declarations, and
references to them inside types or definition bodies are compared by their instantiated
propositions rather than their generated names, so proof-only edits and `_proof_N`
renumbering do not produce false positives.
-/

open Lean System

/-- Read the complete, private declaration data when the file uses the module system. -/
private def declarations (file : FilePath) : IO ModuleData := do
  let exported ← readModuleData file
  if !exported.1.isModule then
    return exported.1
  let server := OLeanLevel.server.adjustFileName file
  let privatePart := OLeanLevel.private.adjustFileName file
  for part in #[server, privatePart] do
    unless ← part.pathExists do
      throw <| IO.userError s!"Missing object file {part}"
  let parts ← readModuleDataParts #[file, server, privatePart]
  let some (data, _) := parts.back?
    | throw <| IO.userError s!"No declaration data in {file}"
  return data

/-- The bodies of definitions and opaque declarations, excluding theorem proofs. -/
private def definitionBody : ConstantInfo → Option Expr
  | .defnInfo info => some info.value
  | .opaqueInfo info => some info.value
  | _ => none

/-- Compare declaration kinds even when their types happen to be the same. -/
private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive type"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Recognize a Lean compiler-generated hoisted proof name segment (`_proof_1`, `_proof_1_2`). -/
private def isHoistedProofSegment (s : String) : Bool :=
  if !s.startsWith "_proof_" then
    false
  else
    match s.toList.drop 7 with
    | c :: rest => c.isDigit && rest.all (fun ch => ch.isDigit || ch == '_')
    | [] => false

/-- True when any string component of `name` is a hoisted proof segment. -/
private def hasHoistedProofSegment : Name → Bool
  | .anonymous => false
  | .str parent seg => isHoistedProofSegment seg || hasHoistedProofSegment parent
  | .num parent _ => hasHoistedProofSegment parent

/-- True when `name` is a compiler-generated hoisted proof theorem in `table`. -/
private def isHoistedProof (table : NameMap ConstantInfo) (name : Name) : Bool :=
  hasHoistedProofSegment name &&
    match table.find? name with
    | some (.thmInfo _) => true
    | _ => false

/-- Wrapper equipping `Expr` with `Expr.equal` so `BinderInfo` is respected in hash-map keys. -/
private structure ExactExpr where
  expr : Expr

private instance : BEq ExactExpr where
  beq a b := a.expr.equal b.expr

private instance : Hashable ExactExpr where
  hash a := hash a.expr

/-- True when `e` is an atomic leaf that requires no recursive traversal or memoization. -/
private def isAtomicNonHoisted (table : NameMap ConstantInfo) : Expr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => true
  | .const n _ => !isHoistedProof table n
  | _ => false

/-- Compare two expressions up to alpha equivalence and hoisted `_proof_N` theorem names.
References to local hoisted proof theorems are compared by their instantiated proposition types,
so `_proof_N` renumbering matches while same-name proposition changes are detected. -/
private partial def exprEqModHoistedProofs
    (oldByName newByName : NameMap ConstantInfo)
    (canShortCircuit : Bool)
    (e1 e2 : Expr) : Bool :=
  (go e1 e2).run' ({} : Std.HashMap (ExactExpr × ExactExpr) Bool)
where
  go (a b : Expr) : StateM (Std.HashMap (ExactExpr × ExactExpr) Bool) Bool := do
    if canShortCircuit && a.equal b then
      return true
    match a, b with
    | .mdata _ a', _ => go a' b
    | _, .mdata _ b' => go a b'
    | _, _ =>
      if isAtomicNonHoisted oldByName a && isAtomicNonHoisted newByName b then
        return match a, b with
          | .bvar i, .bvar j => i == j
          | .fvar x, .fvar y => x == y
          | .mvar x, .mvar y => x == y
          | .sort u, .sort v => u == v
          | .lit x, .lit y => x == y
          | .const n1 lvls1, .const n2 lvls2 => n1 == n2 && lvls1 == lvls2
          | _, _ => false
      let key := (⟨a⟩, ⟨b⟩)
      if let some cached := (← get).get? key then
        return cached
      let eq ← match a, b with
        | .const n1 lvls1, .const n2 lvls2 =>
          if isHoistedProof oldByName n1 && isHoistedProof newByName n2 then
            match oldByName.find? n1, newByName.find? n2 with
            | some (.thmInfo t1), some (.thmInfo t2) =>
              if t1.levelParams.length != lvls1.length || t2.levelParams.length != lvls2.length then
                pure false
              else
                go (t1.type.instantiateLevelParams t1.levelParams lvls1)
                   (t2.type.instantiateLevelParams t2.levelParams lvls2)
            | _, _ => pure false
          else
            pure false
        | .app f1 a1, .app f2 a2 =>
          if !(← go f1 f2) then pure false else go a1 a2
        | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 =>
          if bi1 != bi2 then pure false
          else if !(← go t1 t2) then pure false
          else go b1 b2
        | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 =>
          if bi1 != bi2 then pure false
          else if !(← go t1 t2) then pure false
          else go b1 b2
        | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
          if nd1 != nd2 then pure false
          else if !(← go t1 t2) then pure false
          else if !(← go v1 v2) then pure false
          else go b1 b2
        | .proj tn1 i1 s1, .proj tn2 i2 s2 =>
          if tn1 != tn2 || i1 != i2 then pure false else go s1 s2
        | _, _ => pure false
      modify fun m => m.insert key eq
      return eq

private def optionExprEqModHoistedProofs
    (oldByName newByName : NameMap ConstantInfo)
    (canShortCircuit : Bool) : Option Expr → Option Expr → Bool
  | none, none => true
  | some e1, some e2 => exprEqModHoistedProofs oldByName newByName canShortCircuit e1 e2
  | _, _ => false

def main (args : List String) : IO UInt32 := do
  let [before, after] := args
    | throw <| IO.userError "usage: CompareDecls.lean BEFORE.olean AFTER.olean"
  let old ← declarations before
  let new ← declarations after
  let oldByName := old.constants.foldl (fun table decl => table.insert decl.name decl)
    ({} : NameMap ConstantInfo)
  let newByName := new.constants.foldl (fun table decl => table.insert decl.name decl)
    ({} : NameMap ConstantInfo)
  let canShortCircuit :=
    !oldByName.toArray.any fun (name, prev) =>
      isHoistedProof oldByName name &&
        match newByName.find? name with
        | some (.thmInfo curr) =>
          prev.levelParams != curr.levelParams || !prev.type.equal curr.type
        | _ => true
  let mut differs := false
  for (name, previous) in oldByName.toArray do
    if isHoistedProof oldByName name then
      continue
    match newByName.find? name with
    | none =>
      IO.println s!"removed {name}"
      differs := true
    | some current =>
      let kindChanged := kind previous != kind current
      let typeChanged := previous.levelParams != current.levelParams ||
        !exprEqModHoistedProofs oldByName newByName canShortCircuit previous.type current.type
      let bodyChanged := !optionExprEqModHoistedProofs oldByName newByName canShortCircuit
        (definitionBody previous) (definitionBody current)
      if kindChanged then
        IO.println s!"kind changed {name}"
      if typeChanged then
        IO.println s!"type changed {name}"
      if bodyChanged then
        IO.println s!"definition body changed {name}"
      differs := differs || kindChanged || typeChanged || bodyChanged
  for (name, _) in newByName.toArray do
    if isHoistedProof newByName name then
      continue
    if !oldByName.contains name then
      IO.println s!"added {name}"
      differs := true
  return if differs then 1 else 0
