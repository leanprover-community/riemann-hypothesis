import Lib.Cite.Export
import Lib.Cite.Report

/-!
Tests of `@[cite]`, `cite_source`, `#citations`, `#uncited` and the export. Run them from the
root of the repository, with `Lib.Cite.Export` and `Lib.Cite.Report` built:

    lake env lean scripts/cite/Test.lean

They pass when the file elaborates without errors. The BibTeX file of these tests is
`scripts/cite/test.bib`, and their Literature Links files are `scripts/cite/test.jsonl` and
`scripts/cite/test-stale.jsonl`.
-/

set_option cite.bibFile "scripts/cite/test.bib"

open Lean Elab Command Lib.Cite

/-- `#doc n` shows the docstring of `n`. -/
elab "#doc " n:ident : command => do
  let some d ← findDocString? (← getEnv) n.getId | logInfo "no docstring"
  logInfo d

/-! ### Citations of the BibTeX file -/

/-- A definition. -/
@[cite "testDoi" "Theorem 2.3"]
def a : Nat := 1

/--
info: A definition.

[testDoi], Theorem 2\.3.
-/
#guard_msgs in #doc a

@[cite "testZbl" "§1, p. 2"]
def b : Nat := a + 1

/-- info: [testZbl], §1\, p\. 2. -/
#guard_msgs in #doc b

@[cite "testArxiv" "Lemma 1", cite "testOldArxiv" "p. 3"]
def c : Nat := b + 1

/--
info: [testArxiv], Lemma 1.

[testOldArxiv], p\. 3.
-/
#guard_msgs in #doc c

@[cite "testResolver" "p. 1", cite "testMr" "p. 2"]
def d : Nat := 0

/--
info: [testResolver], p\. 1.

[testMr], p\. 2.
-/
#guard_msgs in #doc d

/-! ### Errors -/

/-- error: A citation must say where in the work the result is: `@[cite "testDoi" "Theorem 2.3"]`. -/
#guard_msgs in @[cite "testDoi"] def noLocator : Nat := 0

/-- error: A citation must say where in the work the result is: `@[cite "testDoi" "Theorem 2.3"]`. -/
#guard_msgs in @[cite "testDoi" " "] def blankLocator : Nat := 0

/-- error: No entry `missing` in the BibTeX file `scripts/cite/test.bib`. -/
#guard_msgs in @[cite "missing" "p. 1"] def missingKey : Nat := 0

/-- error: `bad key` is not a valid BibTeX key. -/
#guard_msgs in @[cite "bad key" "p. 1"] def badKey : Nat := 0

/--
error: The entry `testNone` cannot be cited: it has no `doi`, `zbl`, `mrnumber` or arXiv `eprint`, so nobody can look the work up in a catalogue.
-/
#guard_msgs in @[cite "testNone" "p. 1"] def noIdentifier : Nat := 0

/--
error: The entry `testZbmath` cannot be cited: it has no `doi`, `zbl`, `mrnumber` or arXiv `eprint`, so nobody can look the work up in a catalogue.
-/
#guard_msgs in @[cite "testZbmath" "p. 1"] def onlyZbmath : Nat := 0

/--
error: The entry `testBadDoi` cannot be cited: the field `doi` of `testBadDoi` is `11.5555/bad`, which is not a DOI such as `10.1007/s10240-019-00102-z`.
-/
#guard_msgs in @[cite "testBadDoi" "p. 1"] def badDoi : Nat := 0

/--
error: The entry `testOtherArchive` cannot be cited: it has no `doi`, `zbl`, `mrnumber` or arXiv `eprint`, so nobody can look the work up in a catalogue.
-/
#guard_msgs in @[cite "testOtherArchive" "p. 1"] def otherArchive : Nat := 0

/--
error: The entry `testBadArxiv` cannot be cited: the field `eprint` of `testBadArxiv` is `2101.1`, which is not an arXiv identifier: `YYMM.NNNNN` or `archive/YYMMNNN`.
-/
#guard_msgs in @[cite "testBadArxiv" "p. 1"] def badArxiv : Nat := 0

/--
error: The entry `testBadZbl` cannot be cited: the field `zbl` of `testBadZbl` is `940.14012`, which is not a zbMATH number such as `0940.14012`.
-/
#guard_msgs in @[cite "testBadZbl" "p. 1"] def badZbl : Nat := 0

-- the attribute takes a key and a place, or a source and an entry, and nothing after them:
-- a comment or a field, as the attribute once took, does not parse
/-- info: [true, true, false, false, false, false] -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let attrs := ["cite \"testDoi\" \"p. 1\"", "cite testdb \"1\"",
    "cite \"testDoi\" \"p. 1\" \"a comment\"", "cite \"testDoi\" \"p. 1\" (quote := \"words\")",
    "cite \"testDoi\" \"p. 1\" (form := \"same\")", "cite testdb \"1\" (checked := \"A. Reader\")"]
  logInfo m!"{attrs.map fun s => (Parser.runParserCategory env `attr s).toBool}"

def later : Nat := 0

/-- error: Invalid attribute scope: Attribute `[cite]` must be global, not `local` -/
#guard_msgs in attribute [local cite "testDoi" "p. 1"] later

-- the message names the working directory, so only its start is compared
/-- info: true -/
#guard_msgs in
run_cmd do
  let msg ← try
      liftCoreM <| withOptions (cite.bibFile.set · "scripts/cite/missing.bib") <|
        discard <| citedEntry "testDoi"
      pure ""
    catch e => e.toMessageData.toString
  logInfo m!"{msg.startsWith "Cannot read the BibTeX file `scripts/cite/missing.bib` from"}"

/-! ### Declared sources -/

/-- A source for the tests. -/
cite_source testdb "the test database" (uri := "https://example.com/entry/{id}") (type := "html")
  (registry := "test-db")

cite_source testpdf "a test book" (uri := "https://example.com/book.pdf") (type := "pdf")

@[cite testdb "A 1/2"]
def e : Nat := c + 1

/-- info: [the test database A 1\/2](https://example.com/entry/A%201/2). -/
#guard_msgs in #doc e

@[cite testpdf "Chapter 3"]
def f : Nat := e + 1

/-- info: [a test book Chapter 3](https://example.com/book.pdf). -/
#guard_msgs in #doc f

/-- error: Unknown source `unknowndb`; declare it with `cite_source`. -/
#guard_msgs in @[cite unknowndb "1"] def unknownSource : Nat := 0

/-- error: The cited entry cannot be empty. -/
#guard_msgs in @[cite testdb ""] def emptyEntry : Nat := 0

/-- error: The source `testdb` is already declared, in module `scripts.cite.Test`. -/
#guard_msgs in cite_source testdb "again" (uri := "https://example.com")

/-- error: A source needs an address: `(uri := "https://…")`. -/
#guard_msgs in cite_source nouri "a source without an address"

/-- error: The field `uri` is given twice. -/
#guard_msgs in
cite_source twice "a source" (uri := "https://example.com") (uri := "https://example.org")

/-! ### `#citations` -/

@[stacks 0BR2]
theorem t : True := trivial

theorem g : f = 5 ∧ True := ⟨rfl, t⟩

/--
info: Citations that `g` depends on, among 43 declarations:

a test book (testpdf)
  Chapter 3: f

testArxiv
  Lemma 1: c

testDoi
  Theorem 2.3: a

testOldArxiv
  p. 3: c

testZbl
  §1, p. 2: b

the test database (testdb)
  A 1/2: e

Stacks Tag (Mathlib)
  0BR2: t

6 citations of 6 works; 1 cross-reference to 1 database.
-/
#guard_msgs in #citations g

/--
info: Citations that `a` depends on, among 8 declarations:

testDoi
  Theorem 2.3: a

1 citation of 1 work; 0 cross-references to 0 databases.
-/
#guard_msgs in #citations a

/-! ### `#uncited` -/

/-- An uncited definition for the tests. -/
def uncitedDef : Nat := a + 1

theorem usesUncited : uncitedDef = 2 ∧ True := ⟨rfl, t⟩

/--
info: 2 of the 4 declarations of scripts that `usesUncited` depends on have no citation:

scripts.cite.Test
  uncitedDef, usesUncited
-/
#guard_msgs in #uncited usesUncited in scripts

/-- info: 0 of the 0 declarations of Lib, New that `usesUncited` depends on have no citation. -/
#guard_msgs in #uncited usesUncited in Lib New

/-! ### Volumes and numbers -/

-- the export gives an article's `number` as its issue, and a book's as its number in the series
-- and the `edition`, `address` and `note` of an entry as `edition`, `publisher-place`, `note`
@[cite "testArticle" "p. 46", cite "testNumberOnly" "p. 1", cite "testSeries" "Chapter 2"]
def m : Nat := 0

/-! ### The export -/

@[cite "testDoi" "Theorem 14 (a)"]
def n : Nat := 0

@[cite "testDoi" "Equation (8.2)"]
def o : Nat := 0

cite_source testpage "a test page" (uri := "https://example.com/page")

-- an entry with an editor and a `url` that ends with `.pdf`, a source without a `type`, and a
-- report, whose `number` is its own
@[cite "testChapter" "p. 3", cite testpage "Section 2", cite "testReport" "p. 1"]
def p : Nat := 0

#guard splitPart "Theorem 14 (a)" == ("Theorem 14", some "(a)")
#guard splitPart "Theorem A (i), (ii)" == ("Theorem A", some "(i), (ii)")
#guard splitPart "(8.2) (b')" == ("(8.2)", some "(b')")
#guard splitPart "Equation (8.2)" == ("Equation (8.2)", none)
#guard splitPart "Theorem 3 (see Remark 4)" == ("Theorem 3 (see Remark 4)", none)
#guard splitPart "§1, p. 2" == ("§1, p. 2", none)

-- a second declaration that cites the place that `b` cites
@[cite "testZbl" "§1, p. 2"]
def q : Nat := 0

-- `scripts/cite/test.jsonl` has a line for `a`, with every member that the export copies, and
-- one for `b` and `q`; the other citations have none, and are exported bare
/--
info: Wrote 16 Literature Links annotations to scripts/cite/test-out/citations.jsonl
---
info: {"id":"testArticle:p. 46","object":[{"location":{"declaration":"m","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"DOI":"10.5555/test-article","author":[{"family":"Reader","given":"Anne"}],"container-title":"Journal of Tests","id":"testArticle","issue":"3","issued":{"date-parts":[[2002]]},"page":"45–67","title":"A test article with a volume and a number","type":"article-journal","volume":"12"},"location":{"label":"p. 46","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"p. 46","type":"html","uri":"https://doi.org/10.5555/test-article"}]}
{"id":"testArxiv:Lemma 1","object":[{"location":{"declaration":"c","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"id":"testArxiv","title":"A test entry with an arXiv identifier","type":"document"},"identifiers":{"arxiv":"2101.00001"},"location":{"label":"Lemma 1","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"Lemma 1","type":"html","uri":"https://arxiv.org/abs/2101.00001","version":"v2"}]}
{"id":"testChapter:p. 3","object":[{"location":{"declaration":"p","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"URL":"https://example.com/chapter.pdf","author":[{"family":"Writer","given":"Bo"}],"container-title":"A Book of Tests","editor":[{"family":"Reader","given":"Anne"}],"id":"testChapter","title":"A test chapter with an editor","type":"chapter"},"identifiers":{"zbl":"0000.00001"},"location":{"label":"p. 3","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"p. 3","type":"pdf","uri":"https://example.com/chapter.pdf"}]}
{"id":"testDoi:Equation (8.2)","object":[{"location":{"declaration":"o","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"DOI":"10.5555/test-entry","author":[{"family":"Reader","given":"Anne"},{"family":"Writer","given":"Bo"}],"id":"testDoi","issued":{"date-parts":[[2001]]},"title":"A test entry with a DOI","type":"document"},"location":{"label":"Equation (8.2)","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"Equation (8.2)","type":"html","uri":"https://doi.org/10.5555/test-entry"}]}
{"id":"testDoi:Theorem 14 (a)","object":[{"location":{"declaration":"n","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"DOI":"10.5555/test-entry","author":[{"family":"Reader","given":"Anne"},{"family":"Writer","given":"Bo"}],"id":"testDoi","issued":{"date-parts":[[2001]]},"title":"A test entry with a DOI","type":"document"},"location":{"label":"Theorem 14","part":"(a)","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"Theorem 14 (a)","type":"html","uri":"https://doi.org/10.5555/test-entry"}]}
{"extensions":{"org.leanprover-community.riemann-hypothesis.cite":{"checked":"A. Reader, 2026-12-06","form":"weaker"}},"id":"testDoi:Theorem 2.3","note":"over the naturals only","object":[{"location":{"declaration":"a","module":"scripts.cite.Test"},"role":"states","type":"lean","uri":"https://example.com/repo","version":"abc123"}],"relation":"narrowMatch","status":"partial","subject":[{"citation":{"DOI":"10.5555/test-entry","author":[{"family":"Reader","given":"Anne"},{"family":"Writer","given":"Bo"}],"id":"testDoi","issued":{"date-parts":[[2001]]},"title":"A test entry with a DOI","type":"document"},"identifiers":{"wikidata":"Q1"},"location":{"page":7,"quote":{"exact":"Every test passes."}},"sha256":"6c6a04b64488546e49f0ebb4c6310bb091487b5861b5b525985faec6e80c2e7f","title":"Theorem 2.3","type":"pdf","uri":"https://example.com/test-entry-v2.pdf","version":"v2"}]}
{"id":"testMr:p. 2","object":[{"location":{"declaration":"d","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"id":"testMr","title":"A test entry with a MathSciNet number","type":"document"},"identifiers":{"mr":"0000001"},"location":{"label":"p. 2","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"p. 2","type":"html","uri":"https://mathscinet.ams.org/mathscinet-getitem?mr=0000001"}]}
{"id":"testNumberOnly:p. 1","object":[{"location":{"declaration":"m","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"DOI":"10.5555/test-number-only","container-title":"Journal of Tests","id":"testNumberOnly","issue":"3","title":"A test article with a number and no volume","type":"article-journal"},"location":{"label":"p. 1","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"p. 1","type":"html","uri":"https://doi.org/10.5555/test-number-only"}]}
{"id":"testOldArxiv:p. 3","object":[{"location":{"declaration":"c","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"id":"testOldArxiv","title":"A test entry with an old arXiv identifier","type":"document"},"identifiers":{"arxiv":"math.AG/0601001"},"location":{"label":"p. 3","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"p. 3","type":"html","uri":"https://arxiv.org/abs/math.AG/0601001"}]}
{"id":"testReport:p. 1","object":[{"location":{"declaration":"p","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"DOI":"10.5555/test-report","id":"testReport","number":"7","title":"A test report with a number","type":"report"},"location":{"label":"p. 1","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"p. 1","type":"html","uri":"https://doi.org/10.5555/test-report"}]}
{"id":"testResolver:p. 1","object":[{"location":{"declaration":"d","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"DOI":"10.5555/resolved","id":"testResolver","title":"A test entry whose DOI is an address","type":"document"},"location":{"label":"p. 1","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"p. 1","type":"html","uri":"https://doi.org/10.5555/resolved"}]}
{"id":"testSeries:Chapter 2","object":[{"location":{"declaration":"m","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"DOI":"10.5555/test-series","collection-number":"7","collection-title":"Tests in Mathematics","edition":"Second","id":"testSeries","note":"Read for the tests: the Second edition","publisher":"Test Press","publisher-place":"Testville","title":"A test book with a number in a series","type":"book"},"location":{"label":"Chapter 2","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"Chapter 2","type":"html","uri":"https://doi.org/10.5555/test-series"}]}
{"extensions":{"org.leanprover-community.riemann-hypothesis.cite":{"transcription":"Every test passes."}},"id":"testZbl:§1, p. 2","object":[{"location":{"declaration":"b","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"},{"location":{"declaration":"q","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"citation":{"id":"testZbl","title":"A test entry with a zbMATH number","type":"document"},"identifiers":{"wikidata":"Q2","zbl":"0000.00000"},"location":{"page":2,"rect":[0.1,0.25,0.8,0.05]},"title":"§1, p. 2","type":"pdf","uri":"https://example.com/scan.pdf"}]}
{"id":"testdb:A 1/2","object":[{"location":{"declaration":"e","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"identifiers":{"test-db":"A 1/2"},"title":"the test database A 1/2","type":"html","uri":"https://example.com/entry/A%201/2"}]}
{"id":"testpage:Section 2","object":[{"location":{"declaration":"p","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"location":{"label":"Section 2","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"a test page Section 2","type":"generic","uri":"https://example.com/page"}]}
{"id":"testpdf:Chapter 3","object":[{"location":{"declaration":"f","module":"scripts.cite.Test"},"type":"lean","uri":"https://example.com/repo","version":"abc123"}],"subject":[{"location":{"label":"Chapter 3","profile":"https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"},"title":"a test book Chapter 3","type":"pdf","uri":"https://example.com/book.pdf"}]}
-/
#guard_msgs in
run_cmd do
  liftCoreM <| exportCitations "scripts/cite/test-out" "https://example.com/repo" "abc123"
    "scripts/cite/test.jsonl"
  logInfo (← IO.FS.readFile "scripts/cite/test-out/citations.jsonl")
  IO.FS.removeDirAll "scripts/cite/test-out"

-- a second export writes the same bytes, and without a Literature Links file every citation is
-- exported bare
/-- info: (true, (16, 17)) -/
#guard_msgs in
run_cmd do
  let lines (links : String) := liftCoreM <| annotations "https://example.com/repo" "abc123" links
  let once ← lines "scripts/cite/test.jsonl"
  let twice ← lines "scripts/cite/test.jsonl"
  let bare ← lines "scripts/cite/none.jsonl"
  logInfo m!"{(once == twice, once.size, bare.size)}"

-- lines that belong to no citation: a place, a module and a type that are not the citation's,
-- a subject without a `citation`, and a line given twice
/--
error: cannot export the citations: `scripts/cite/test-stale.jsonl` does not agree with the `@[cite]` attributes.
  the line for `a`, `testDoi`, `Theorem 2.4` belongs to no citation: `a` cites `testDoi` at `Theorem 2.3`
  the line for `a`, `testDoi`, `Theorem 2.3` gives the module `scripts.cite.Other`, and `a` is in `scripts.cite.Test`
  the line for `a`, `testDoi`, `Theorem 2.3` gives the `citation.type` `book`, and the BibTeX entry is `document`
  the line {"object":[{"location":{"declaration":"e"},"type":"lean","uri":"../.."}],"subject":[{"title":"A 1/2","type":"html","uri":"https://example.com/entry/A%201/2"}]} needs a subject with `citation.id` and `title`, and an object with `location.declaration`
  two lines for `b`, `testZbl`, `§1, p. 2`
-/
#guard_msgs in
run_cmd do
  liftCoreM <| exportCitations "scripts/cite/test-out" "https://example.com/repo" "abc123"
    "scripts/cite/test-stale.jsonl"

/--
error: cannot export the citations: No entry `missing` in the BibTeX file `scripts/cite/test.bib`.
-/
#guard_msgs in
run_cmd do
  modifyEnv (citeExt.addEntry · { declName := ``a, source := .bib "missing", id := "p. 1" })
  liftCoreM <| exportCitations "scripts/cite/test-out" "https://example.com/repo" "abc123"
