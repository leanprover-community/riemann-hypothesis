/-
Writes every declaration name, and every module name, of the environment that imports all
modules under `src/Lib` and `src/New`, and `Statements` and `Main` (and so Mathlib and Tau Ceti),
to a text file, one per line. Private names are written under their user-facing name. Module
names are prefixed with `module `. `scripts/doc_names.py` reads the file.

Run from the repository root, after `lake exe cache get` and `lake build`:

    lake env lean --run scripts/DocNamesDump.lean doc-names.txt
-/
import Lean

open Lean

/-- The `.lean` files under `d`, recursively. -/
partial def leanFiles (d : System.FilePath) : IO (Array System.FilePath) := do
  let mut acc := #[]
  for e in ← d.readDir do
    if ← e.path.isDir then
      acc := acc ++ (← leanFiles e.path)
    else if e.path.extension == some "lean" then
      acc := acc.push e.path
  return acc

/-- The module name of the file `src/A/B/C.lean`, namely `A.B.C`. -/
def moduleNameOf (f : System.FilePath) : Name :=
  ((f.withExtension "").components.drop 1).foldl Name.mkStr .anonymous

def main (args : List String) : IO UInt32 := do
  let out : System.FilePath := args.headD "doc-names.txt"
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut missing : Array Name := #[]
  for sub in ["Lib", "New"] do
    for f in ← leanFiles ("src" / sub) do
      let m := moduleNameOf f
      if ← (← findOLean m).pathExists then
        imports := imports.push { module := m }
      else
        missing := missing.push m
  -- The main theorems and their statements, which docstrings also cite.
  for m in [`Statements, `Main] do
    if ← (← findOLean m).pathExists then
      imports := imports.push { module := m }
  unless missing.isEmpty do
    IO.eprintln s!"warning: {missing.size} module(s) are not built and are skipped; names \
      declared only there will be reported as missing. Run `lake build Lib New` first. \
      The first few: {missing.toList.take 5}"
  let env ← importModules imports {} (trustLevel := 1024)
  let h ← IO.FS.Handle.mk out .write
  let mut count := 0
  for m in env.header.moduleNames do
    h.putStrLn s!"module {m.toString (escape := false)}"
  for (n, _) in env.constants.toList do
    let n := (privateToUserName? n).getD n
    unless n.isInternalDetail do
      h.putStrLn (n.toString (escape := false))
      count := count + 1
  IO.println s!"wrote {count} declarations from {imports.size} modules to {out}"
  return 0
