module

public meta import Lean.Data.Json.Elab
public meta import Lean.Elab.Command
public meta import Lib.Cite
public import Mathlib.Init

/-!
# Citations as Literature Links annotations

`exportCitations` writes a
[Literature Links](https://github.com/mathlib-initiative/literature-links) folder: the file
`citations.jsonl` in the folder it is given, with one annotation per line for every citation that
`@[cite]` recorded in the environment, sorted by `id` and then by declaration. Every line is
complete, so the folder has no `_defaults.json`. `scripts/cite/Export.lean` runs it with `Main`
imported.

`@[cite]` records a declaration, a work and a place in it. What else there is to say about a
citation is a line of `docs/literature-links/citations.jsonl`, itself a Literature Links
annotation, such as (on one line)

    {"subject":[{"type":"pdf","uri":"https://www.jmilne.org/math/Books/ADTnot.pdf",
        "sha256":"2c61…fb31","citation":{"id":"milne2006","type":"book"},
        "title":"Chapter I, Corollary 2.3",
        "location":{"page":36,"quote":{"exact":"group has order prime to char"}}}],
      "object":[{"type":"lean","uri":"../..",
        "location":{"declaration":"New.DiscreteModule.local_duality_card_dvd"}}],
      "note":"only a divisibility, by descent from an open subgroup of index prime to `#M`",
      "extensions":{"org.leanprover-community.riemann-hypothesis.cite":{"form":"weaker",
        "transcription":"Let M be a finitely generated G-module whose torsion subgroup has order
          prime to char(K). Then cup-product defines isomorphisms …"}}}

The subject is the copy of the work that was read: its `type`, `uri`, `version` and `sha256`, the
passage as its `location`, the place as its `title`, and a `citation` with only the BibTeX key as
`id` and the `type`. The object is the declaration in the checkout that holds the file. `relation`
is read "the cited passage *relation* the declaration", and `note` is a comment. The extension
`citeExtension` holds what Literature Links has no field for: `form`, a word for how the
declaration stands to the passage when no relation says it; `transcription`, the sentence of the
passage as its reader typed it, where the `location` has only a few words of the page or a box;
and `checked`, who compared the two and when.

The export joins the file with the citations and copies; it does not interpret.

* A line belongs to the citation whose declaration its object names, in `location.declaration` as
  Lean prints it and, if the line gives one, `location.module`, and whose key and place are its
  subject's `citation.id` and `title`, as exact strings. A line with several Lean ends needs a
  citation on each, and is exported once.
* The line is exported completed: `citation` is the BibTeX entry as a CSL-JSON item, with its DOI
  as `DOI`; `identifiers` gets the entry's arXiv identifier, zbMATH number and MathSciNet number,
  under `arxiv`, `zbl` and `mr`; each Lean end gets its `module`, the repository as `uri` and the
  exported commit as `version`; and `id` is `key:place`, unless the line has one. Everything else
  is as in the file.
* A line that belongs to no citation, or two lines for one citation, stop the export, with a
  message that names the line and the places at which that declaration cites that work.
* A citation without a line is exported bare. Its subject is the entry's `url`, else the address
  of its DOI, arXiv identifier, zbMATH number or MathSciNet number, with the `citation` and
  `identifiers` above; the place is its `title` and its `location` under the profile
  `numberedItem`, whose `label` is the place and whose `part` narrows it, as in `Theorem 14 (a)`.
  It has no `relation`: it says that the declaration formalizes the place, not how the two stand.
* A citation of a declared source takes no line, and is exported bare. Its subject is the entry's
  address; its `type` is the source's field `type`, which must be one of `endTypes`, and otherwise
  `html` when the entries have addresses of their own and `generic` when they share the source's;
  in that case the entry is a place in the source and gets the `location` above. A source's field
  `registry` goes in `identifiers`.

The CSL-JSON fields are the BibTeX ones without their braces: LaTeX in them, such as the accent
in `P\'eriodes`, is kept as it is written. The export reads the BibTeX file again and checks every
cited entry as `@[cite]` does, writing nothing if one fails. This catches a change to the file
after which Lake did not rebuild a citing module.
-/

public meta section

open Lean Elab Command Json

namespace Lib.Cite

/-- The Literature Links types of an end: the kind of document that holds it. -/
def endTypes : List String := ["pdf", "latex", "html", "lean", "generic"]

/-- Whether `key` is a valid `identifiers` key: nonempty, and without the whitespace, controls,
bidirectional and zero-width marks excluded by *References* in the Literature Links spec. -/
def isIdentifiersKey (key : String) : Bool :=
  !key.isEmpty && key.all fun c =>
    let n := c.toNat
    !(n ≤ 0x20 || (0x7f ≤ n && n ≤ 0xa0) || n == 0x61c || n == 0x1680 ||
      (0x2000 ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202f) ||
      (0x205f ≤ n && n ≤ 0x206f) || n == 0x3000 || n == 0xfeff || n == 0xfffe || n == 0xffff)

/-- `s`, unless it is empty. -/
def nonempty? (s : String) : Option String := if s.isEmpty then none else some s

/-- The key, in an annotation's `extensions`, of what is said about a citation and Literature
Links has no field for. -/
def citeExtension : String := "org.leanprover-community.riemann-hypothesis.cite"

/-- The location profile of a numbered place of a work, such as `Theorem 14`. -/
def numberedItem : String := "https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"

/-! ### Places -/

/-- Whether `s` is the part of a numbered place, as `(a)` or `(i), (ii)`: short pieces in
parentheses, separated by commas. -/
def isPart (s : String) : Bool :=
  (s.splitOn ", ").all fun piece =>
    match piece.toList with
    | '(' :: rest => rest.getLast? == some ')' && 2 ≤ rest.length && rest.length ≤ 5 &&
      rest.dropLast.all fun c => c.isAlphanum || c == '.' || c == '\''
    | _ => false

/-- The label and the part of a locator: `Theorem 14` and `(a)` for `Theorem 14 (a)`. A locator
has a part when it ends with one after a number, as here, or after a capital, as in
`Theorem A (ii)`; otherwise the whole of it is the label, as for `Equation (8.2)`. -/
def splitPart (locator : String) : String × Option String :=
  match locator.splitOn " (" with
  | label :: rest@(_ :: _) =>
    let part := "(" ++ " (".intercalate rest
    let number := ((label.splitOn " ").getLast?.getD "").toList
    if isPart part && (number.any Char.isDigit ||
        (!number.isEmpty && number.all fun c => c.isUpper || c == '.')) then (label, some part)
    else (locator, none)
  | _ => (locator, none)

/-- The location of the place `locator` of a work, under the profile `numberedItem`. -/
def placeLocation (locator : String) : Json :=
  let (label, part) := splitPart locator
  Json.mkObj <| [("profile", toJson numberedItem), ("label", toJson label)] ++ opt "part" part

/-! ### CSL-JSON -/

/-- `s` without its braces. -/
def unbrace (s : String) : String := (s.replace "{" "").replace "}" ""

/-- The pieces of `s` between the characters satisfying `sep` outside braces. -/
def splitTop (s : String) (sep : Char → Bool) : List String :=
  let (parts, cur, _) := s.foldl (init := (#[], "", 0)) fun (parts, cur, depth) c =>
    if depth == 0 && sep c then (parts.push cur, "", depth)
    else (parts, cur.push c, if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)
  (parts.push cur).toList

/-- A CSL-JSON name: `family` and `given` from `Last, First` or `First Last`, else `literal`. -/
def cslName (words : List String) : Json :=
  let name := " ".intercalate words
  let literal := json% { literal : $(unbrace name) }
  let person (family given : String) :=
    let family := squash (unbrace family)
    let given := squash (unbrace given)
    if family.isEmpty || given.isEmpty then literal
    else json% { family : $(family), given : $(given) }
  match splitTop name (· == ','), words.dropLast, words.getLast? with
  | [family, given], _, _ => person family given
  | [_], given@(_ :: _), some family => person family (" ".intercalate given)
  | _, _, _ => literal

/-- The CSL-JSON names of a BibTeX name list: names separated by ` and ` outside braces. -/
def cslNames (names : String) : Array Json :=
  let words := (splitTop (squash names) (· == ' ')).filter (!·.isEmpty)
  ((words.splitOn "and").filter (!·.isEmpty)).toArray.map cslName

/-- The CSL-JSON type of a BibTeX entry type. -/
def cslType : String → String
  | "article" => "article-journal"
  | "book" => "book"
  | "incollection" | "inbook" => "chapter"
  | "inproceedings" => "paper-conference"
  | "phdthesis" | "mastersthesis" => "thesis"
  | "techreport" => "report"
  | _ => "document"

/-- The CSL-JSON variable for the BibTeX field `number` of an entry of type `type`: the issue of
a journal, the number of a book in its series, and otherwise the number of the work itself, such
as that of a report. -/
def cslNumber : String → String
  | "article" => "issue"
  | "book" | "incollection" | "inbook" | "inproceedings" | "proceedings" => "collection-number"
  | _ => "number"

/-- The value of the identifier `name` of the entry, when it has a well-formed one. -/
def BibEntry.identifier? (e : BibEntry) (name : String) : Option String :=
  match e.identifiers with
  | .ok ids => (ids.find? (·.1 == name)).map (·.2)
  | .error _ => none

/-- The CSL-JSON item of a BibTeX entry. -/
def BibEntry.csl (e : BibEntry) : Json :=
  let year := (e.field? "year").map squash |>.filter fun y => !y.isEmpty && y.all Char.isDigit
  (json% { id : $(e.key), type : $(cslType e.type) }).mergeObj <| Json.mkObj <|
    opt "title" ((e.field? "title").map fun t => squash (unbrace t)) ++
    opt "author" ((e.field? "author").map cslNames) ++
    opt "editor" ((e.field? "editor").map cslNames) ++
    opt "container-title" (((e.field? "journal").orElse fun _ => e.field? "booktitle").map
      fun t => squash (unbrace t)) ++
    opt "collection-title" ((e.field? "series").map fun t => squash (unbrace t)) ++
    opt "volume" ((e.field? "volume").map squash) ++
    opt (cslNumber e.type) ((e.field? "number").map squash) ++
    opt "page" ((e.field? "pages").map fun p => (squash p).replace "--" "–") ++
    opt "edition" ((e.field? "edition").map fun t => squash (unbrace t)) ++
    opt "publisher" ((e.field? "publisher").map fun t => squash (unbrace t)) ++
    opt "publisher-place" ((e.field? "address").map fun t => squash (unbrace t)) ++
    opt "note" ((e.field? "note").map fun t => squash (unbrace t)) ++
    opt "issued" (year.map fun y => json% { "date-parts" : [[$(y.toNat!)]] }) ++
    opt "DOI" (e.identifier? "doi") ++
    opt "URL" ((e.field? "url").map squash)

/-- The address of a BibTeX entry, its `url` or else the address of one of its identifiers, and
the version of the work there, when the address is arXiv's and the identifier names one. -/
def BibEntry.address (e : BibEntry) : Option (String × Option String) :=
  let arxiv (id : String) : String × Option String :=
    let bare := String.ofList (dropVersion id.toList)
    (s!"https://arxiv.org/abs/{bare}", nonempty? (id.drop bare.length).toString)
  let plain (uri : String) : String × Option String := (uri, none)
  ((e.field? "url").map (plain <| squash ·)).orElse fun _ =>
  ((e.identifier? "doi").map (plain s!"https://doi.org/{·}")).orElse fun _ =>
  ((e.identifier? "eprint").map arxiv).orElse fun _ =>
  ((e.identifier? "zbl").map (plain s!"https://zbmath.org/?q=an:{·}")).orElse fun _ =>
  (e.identifier? "mrnumber").map (plain s!"https://mathscinet.ams.org/mathscinet-getitem?mr={·}")

/-- The identifiers of a BibTeX entry other than its DOI, which its CSL-JSON item has, under
their Literature Links keys: the arXiv identifier without its version, the zbMATH number and the
MathSciNet number. -/
def BibEntry.otherIdentifiers (e : BibEntry) : Option Json :=
  let ids := opt "arxiv" ((e.identifier? "eprint").map fun id =>
      String.ofList (dropVersion id.toList)) ++
    opt "zbl" (e.identifier? "zbl") ++ opt "mr" (e.identifier? "mrnumber")
  if ids.isEmpty then none else some (Json.mkObj ids)

/-! ### Annotations -/

/-- The type of the entries of `s`: its field `type`, else `html` or, without `{id}`, `generic`. -/
def endType (s : Source) : String :=
  (s.field? "type").getD <| if s.uri.contains "{id}" then "html" else "generic"

/-- The Lean end of an annotation: the declaration `decl` of `module`, at `commit` of `repo`. -/
def leanEnd (decl module repo commit : String) : Json :=
  json% { type : "lean", uri : $(repo), version : $(commit),
    location : { declaration : $(decl), module : $(module) } }

/-- The `id` and subject end of the bare annotation of the citation `c`, given the BibTeX entries
`bib`. -/
def subject (bib : Array BibEntry) (c : Citation) : CoreM (String × Json) := do
  match c.source with
  | .source name =>
    let s ← findSource name
    let type := endType s
    unless endTypes.contains type do
      throwError "the field `type` of the source `{name}` is `{type}`, not one of \
        {", ".intercalate endTypes}"
    if let some key := s.field? "registry" then
      unless isIdentifiersKey key do
        throwError "the registry `{key}` of the source `{name}` is not a valid identifiers key"
    let subjectEnd := json% { type : $(type), uri : $(s.entryUri c.id),
      title : $(s!"{s.title} {c.id}") }
    return (s!"{name.toString (escape := false)}:{c.id}", subjectEnd.mergeObj <| Json.mkObj <|
      opt "location" (if s.uri.contains "{id}" then none else some (placeLocation c.id)) ++
      opt "identifiers" ((s.field? "registry").map fun key => Json.mkObj [(key, toJson c.id)]))
  | .bib key =>
    let some e := bib.find? (·.key == key)
      | throwError "the BibTeX file has no entry `{key}`"
    let some (uri, version) := e.address
      | throwError "the entry `{key}` has no `url` and no identifier with an address"
    let subjectEnd := json% { type : $(if uri.toLower.endsWith ".pdf" then "pdf" else "html"),
      uri : $(uri), title : $(c.id), location : $(placeLocation c.id), citation : $(e.csl) }
    return (s!"{key}:{c.id}", subjectEnd.mergeObj <| Json.mkObj <|
      opt "version" version ++ opt "identifiers" e.otherIdentifiers)

/-! ### The Literature Links file -/

/-- A citation as a line of the Literature Links file names it. -/
structure Tag where
  /-- The citation. -/
  cite : Citation
  /-- The citing declaration, as Lean prints it. -/
  decl : String
  /-- The module of the citing declaration. -/
  module : String
  deriving Inhabited, BEq

/-- The string at the path `path` of `j`, when there is one. -/
def str? (j : Json) (path : List String) : Option String :=
  (path.foldlM (fun (j : Json) key => (j.getObjVal? key).toOption) j).bind (·.getStr?.toOption)

/-- The ends of the side `side` of the annotation `a`: its `subject` or its `object`. -/
def ends (a : Json) (side : String) : Array Json :=
  ((a.getObjVal? side).bind (·.getArr?)).toOption.getD #[]

/-- Whether the Lean end `o` names the declaration of `t`, in its module if `o` gives one. -/
def Tag.isAt (t : Tag) (o : Json) : Bool :=
  str? o ["location", "declaration"] == some t.decl &&
    (str? o ["location", "module"]).all (· == t.module)

/-- The key of the BibTeX entry or the name of the source that `t` cites. -/
def Tag.work (t : Tag) : String :=
  match t.cite.source with
  | .bib key => key
  | .source name => name.toString (escape := false)

/-- The annotations of the Literature Links file `links`, one per line; none without the file. -/
def readLinks (links : System.FilePath) : CoreM (Array Json) := do
  unless ← links.pathExists do return #[]
  (← IO.FS.lines links).filter (!·.all Char.isWhitespace) |>.mapM fun line =>
    match Json.parse line with
    | .ok a => pure a
    | .error msg => throwError "cannot export the citations: a line of `{links}` is not JSON \
        ({msg}): {line}"

/-- The citations among `tags` that the line `a` of the Literature Links file belongs to: one for
each of its Lean ends and each of its cited places. It is an error if there is none, or if one of
them is not a citation. -/
def tagsOf (bib : Array BibEntry) (tags : Array Tag) (a : Json) : Except String (Array Tag) := do
  let places := (ends a "subject").filterMap fun s =>
    (str? s ["citation", "id"]).bind fun key => (str? s ["title"]).map fun place => (key, place, s)
  let lean := (ends a "object").filter (str? · ["location", "declaration"] |>.isSome)
  if places.isEmpty || lean.isEmpty then
    throw s!"the line {a.compress} needs a subject with `citation.id` and `title`, and an object \
      with `location.declaration`"
  let mut found := #[]
  for o in lean do
    for (key, place, s) in places do
      let decl := (str? o ["location", "declaration"]).getD ""
      let cited := tags.filter fun t => t.decl == decl && t.cite.source == .bib key
      let some t := cited.find? (·.cite.id == place)
        | throw s!"the line for `{decl}`, `{key}`, `{place}` belongs to no citation: `{decl}` \
            cites `{key}` at {if cited.isEmpty then "no place" else
              ", ".intercalate (cited.map (s!"`{·.cite.id}`")).toList}"
      unless t.isAt o do
        throw s!"the line for `{decl}`, `{key}`, `{place}` gives the module \
          `{(str? o ["location", "module"]).getD ""}`, and `{decl}` is in `{t.module}`"
      let type := (bib.find? (·.key == key)).map (cslType ·.type)
      unless str? s ["citation", "type"] == type do
        throw s!"the line for `{decl}`, `{key}`, `{place}` gives the `citation.type` \
          `{(str? s ["citation", "type"]).getD ""}`, and the BibTeX entry is `{type.getD ""}`"
      found := found.push t
  return found

/-- The line `a` of the Literature Links file as it is exported, for the citations `tags` that it
belongs to: `citation` and `identifiers` from the BibTeX entries `bib`, the Lean ends with their
module at `commit` of `repo`, and the `id`. -/
def complete (bib : Array BibEntry) (tags : Array Tag) (repo commit : String) (a : Json) : Json :=
  let subject := (ends a "subject").map fun s =>
    match (str? s ["citation", "id"]).bind fun key => bib.find? (·.key == key) with
    | none => s
    | some e =>
      let ids := ((s.getObjVal? "identifiers").toOption.getD (Json.mkObj [])).mergeObj
        (e.otherIdentifiers.getD (Json.mkObj []))
      (s.setObjVal! "citation" e.csl).mergeObj <| Json.mkObj <|
        if ids == Json.mkObj [] then [] else [("identifiers", ids)]
  let object := (ends a "object").map fun o =>
    match tags.find? (·.isAt o) with
    | none => o
    | some t => o.mergeObj <| json% { uri : $(repo), version : $(commit),
        location : $(((o.getObjVal? "location").toOption.getD (Json.mkObj [])).setObjVal! "module"
          t.module) }
  let id := tags[0]?.map fun t => s!"{t.work}:{t.cite.id}"
  (Json.mkObj (opt "id" id)).mergeObj <| a.mergeObj <|
    json% { subject : $(subject), object : $(object) }

/-- The annotations of every citation in the environment, one JSON line each, sorted by `id`, then
by declaration: the lines of the Literature Links file `links`, completed, and a bare annotation
for each citation without a line. Every cited BibTeX entry is checked again, as `@[cite]` checks
it. -/
def annotations (repo commit : String) (links : System.FilePath) : CoreM (Array String) := do
  let env ← getEnv
  let cites := citations env
  let keys := (cites.filterMap fun c => match c.source with
    | .bib key => some key
    | .source _ => none).toList.eraseDups
  let mut errors := #[]
  for key in keys do
    try discard <| citedEntry key catch e => errors := errors.push (← e.toMessageData.toString)
  unless errors.isEmpty do
    throwError "cannot export the citations: {" ".intercalate errors.toList}"
  let bib ← if keys.isEmpty then pure #[] else readBib
  let tags : Array Tag := cites.map fun c =>
    { cite := c, decl := (privateToUserName c.declName).toString,
      module := match env.getModuleIdxFor? c.declName with
        | some idx => env.allImportedModuleNames[idx.toNat]!.toString
        | none => env.mainModule.toString }
  let mut lines := #[]
  let mut joined := #[]
  for a in ← readLinks links do
    match tagsOf bib tags a with
    | .error msg => errors := errors.push msg
    | .ok found =>
      if let some t := found.find? joined.contains then
        errors := errors.push s!"two lines for `{t.decl}`, `{t.work}`, `{t.cite.id}`"
      joined := joined ++ found
      let annotation := complete bib found repo commit a
      lines := lines.push ((str? annotation ["id"]).getD "", found[0]!.decl, annotation.compress)
  unless errors.isEmpty do
    throwError "cannot export the citations: `{links}` does not agree with the `@[cite]` \
      attributes.{String.join (errors.toList.eraseDups.map ("\n  " ++ ·))}"
  for t in tags do
    if joined.contains t then continue
    try
      let (id, subjectEnd) ← subject bib t.cite
      let annotation := json% { id : $(id), subject : [$(subjectEnd)],
        object : [$(leanEnd t.decl t.module repo commit)] }
      lines := lines.push (id, t.decl, annotation.compress)
    catch e => errors := errors.push (← e.toMessageData.toString)
  unless errors.isEmpty do
    throwError "cannot export the citations: {"; ".intercalate errors.toList.eraseDups}"
  -- a canonical order, by `id`, then declaration, keeps the published file stable
  let sorted := lines.qsort fun a b =>
    (compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2 b.2.2)).isLT
  return sorted.map (·.2.2)

/-- The file of the annotations in the folder that `exportCitations` writes. -/
def citationsFile : String := "citations.jsonl"

/-- Write the annotations of every citation in the environment to the file `citationsFile` of
the folder `out`, one per line, with the Lean ends at `commit` of `repo`, joined with the
Literature Links file `links`. -/
def exportCitations (out : System.FilePath) (repo commit : String)
    (links : System.FilePath := "docs/literature-links/citations.jsonl") : CoreM Unit := do
  let lines ← annotations repo commit links
  IO.FS.createDirAll out
  IO.FS.writeFile (out / citationsFile) (String.join (lines.toList.map (· ++ "\n")))
  logInfo m!"Wrote {lines.size} Literature Links annotations to {out / citationsFile}"

end Lib.Cite
