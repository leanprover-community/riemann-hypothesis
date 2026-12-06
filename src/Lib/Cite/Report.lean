module

public meta import Lean.Elab.Command
public meta import Lib.Cite
public meta import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Init

/-!
# The citations that a declaration depends on

`#citations d` lists the citations of `d` and of every declaration that `d` depends on through
types, values and proofs: those that `@[cite]` records, and Mathlib's cross-references
`@[stacks]`, `@[kerodon]`, `@[wikidata]` and the others. It groups them by work and gives the
declarations that cite each place. It reads the environment only: what
`docs/literature-links/citations.jsonl` says about a citation is not shown.

`#uncited d in Lib New` lists, by module, the declarations in the modules `Lib.*` and `New.*`
that `d` depends on and that have neither a citation nor a cross-reference: what is left to cite,
or to leave uncited because it is no one's result. It skips what Lean generates: auxiliary
declarations, constructors and recursors.

In a file that starts with `module`, the proofs of imported theorems are not loaded, so the
commands only follow their statements, and they say so. To follow the proofs, run them from a
file without `module`, as `scripts/cite/Citations.lean` does for `riemannHypothesis`.
-/

public meta section

open Lean Elab Command

namespace Lib.Cite

/-- The declarations that `root` depends on, itself included: the constants in their types and
values, and the constructors of the inductive types among them. -/
def dependencies (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    todo := info.getUsedConstantsAsSet.foldl (init := todo) fun todo m =>
      if seen.contains m then todo else todo.push m
    if let .inductInfo v := info then todo := todo ++ v.ctors.toArray
  return seen

/-- Every cross-reference of Mathlib's `@[stacks]` and the other cross-reference attributes. -/
def crossRefs (env : Environment) : Array Mathlib.CrossRef.Tag :=
  let tags := PersistentEnvExtension.getState Mathlib.CrossRef.tagExt env
  tags.2.flatten.appendList tags.1

/-- The title of a cited work, as `#citations` lists it. -/
def workTitle (env : Environment) : CitedSource → String
  | .bib key => key
  | .source name => match sourceDecls env name with
    | #[s] => s!"{s.title} ({name})"
    | _ => name.toString

/-- The comment `c` on one line, in parentheses unless it already is, after a space; or nothing. -/
def showComment (c : String) : String :=
  let c := squash c
  if c.isEmpty then "" else if c.startsWith "(" && c.endsWith ")" then s!" {c}" else s!" ({c})"

/-- `n` followed by `word`, with an `s` unless `n` is one. -/
def count (n : Nat) (word : String) : String := s!"{n} {word}{if n == 1 then "" else "s"}"

/-- Warn, in a file that starts with `module`, that the proofs of imported theorems are not
followed. -/
def warnIfModule (command : String) : CommandElabM Unit := do
  if (← getEnv).header.isModule then
    logWarning m!"This file starts with `module`, so the proofs of imported theorems are not \
      loaded and only their statements are followed. Run `{command}` from a file without \
      `module` to follow the proofs."

/-- The module that declares `n`. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.allImportedModuleNames[idx.toNat]!
  | none => env.mainModule

/-- Whether Lean generated the declaration `n`: an auxiliary declaration, a constructor or a
recursor. -/
def isGenerated (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n ||
    (env.find? n).any fun info => info matches .ctorInfo _ | .recInfo _

/-- `#citations d` lists the citations that the declaration `d` depends on. -/
syntax (name := citationsCmd) "#citations " ident : command

@[command_elab citationsCmd]
def elabCitations : CommandElab
  | `(command| #citations $id:ident) => do
    let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let env ← getEnv
    warnIfModule "#citations"
    let deps := dependencies env root
    let cites := (citations env).filter (deps.contains ·.declName)
    let tags := (crossRefs env).filter (deps.contains ·.declName)
    let mut lines := #[s!"Citations that `{root}` depends on, among {deps.size} declarations:"]
    -- `@[cite]` citations, by work, then by place and declaration
    let works := (cites.map (workTitle env ·.source)).toList.eraseDups.toArray.qsort (· < ·)
    for w in works do
      lines := lines.push s!"\n{w}"
      let here := (cites.filter (workTitle env ·.source == w)).qsort fun a b =>
        a.id < b.id || (a.id == b.id && a.declName.toString < b.declName.toString)
      for c in here do
        lines := lines.push s!"  {c.id}: {c.declName}"
    -- Mathlib's cross-references, by database, then by tag and declaration
    let dbs := (tags.map (·.database.label)).toList.eraseDups.toArray.qsort (· < ·)
    for db in dbs do
      lines := lines.push s!"\n{db} (Mathlib)"
      let here := (tags.filter (·.database.label == db)).qsort fun a b =>
        a.tag < b.tag || (a.tag == b.tag && a.declName.toString < b.declName.toString)
      for t in here do
        lines := lines.push s!"  {t.tag}{showComment t.comment}: {t.declName}"
    lines := lines.push s!"\n{count cites.size "citation"} of {count works.size "work"}; \
      {count tags.size "cross-reference"} to {count dbs.size "database"}."
    logInfo (String.intercalate "\n" lines.toList)
  | _ => throwUnsupportedSyntax

/-- `#uncited d in Lib New` lists the declarations in the modules `Lib.*` and `New.*` that `d`
depends on and that have neither a citation nor a cross-reference. -/
syntax (name := uncitedCmd) "#uncited " ident " in" (ppSpace ident)+ : command

@[command_elab uncitedCmd]
def elabUncited : CommandElab
  | `(command| #uncited $id:ident in $roots:ident*) => do
    let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let env ← getEnv
    warnIfModule "#uncited"
    let roots := roots.map (·.getId)
    let cited : NameHashSet := ((citations env).map (·.declName) ++
      (crossRefs env).map (·.declName)).foldl (·.insert ·) {}
    let here := (dependencies env root).toArray.filter fun n =>
      roots.any (·.isPrefixOf (moduleOf env n)) && !isGenerated env n
    let uncited := here.filter (!cited.contains ·)
    let modules := (uncited.map (moduleOf env)).toList.eraseDups.toArray.qsort
      (·.toString < ·.toString)
    let mut lines := #[s!"{uncited.size} of the {count here.size "declaration"} of \
      {", ".intercalate (roots.map (·.toString)).toList} that `{root}` depends on have no \
      citation{if uncited.isEmpty then "." else ":"}"]
    for m in modules do
      let names := ((uncited.filter (moduleOf env · == m)).map
        (privateToUserName · |>.toString)).qsort (· < ·)
      lines := lines.push s!"\n{m}\n  {", ".intercalate names.toList}"
    logInfo (String.intercalate "\n" lines.toList)
  | _ => throwUnsupportedSyntax

end Lib.Cite
