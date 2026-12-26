#!/usr/bin/env python3
"""Report backticked names in docstrings of src/Lib and src/New that name nothing.

Reads the name list written by scripts/DocNamesDump.lean and checks, for each backticked
identifier in a declaration docstring or module doc, that some declaration, namespace or
module of that name exists. Short names are resolved as Lean would resolve them from where
the docstring stands: against the enclosing namespaces, the namespace of the declaration it
documents, and the namespaces opened in the file. Names that these files re-export with `export`
count as well; the list lacks them, as they are aliases and not declarations.

A name is reported when no declaration anywhere has that name or ends with it, so it is almost
certainly stale. A name that some declaration ends with is not reported even when Lean would not
resolve it from the docstring, as docstrings often shorten names.

Usage, from the repository root:

    python3 scripts/doc_names.py doc-names.txt

A word without a dot or an underscore is checked only if it has a capital letter and at least
four characters; other words are mostly variables and tactics. So a stale `jet` is not caught,
and neither is a stale name that another declaration still ends with.

References listed in scripts/nolints-doc-names.txt, as `path: name`, are not reported. A line
covers every occurrence of that name in that file.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

IDENT = r"[^\W\d][\w'!?₀-₉ₐ-ₜ]*"
NAME_RE = re.compile(rf"(?:{IDENT})(?:\.(?:{IDENT}))*")
BACKTICK_RE = re.compile(r"`([^`\n]+)`")

# Pieces of a Lean source file, in the order they appear. Docstrings and module docs are kept,
# other comments and strings are skipped so that the keywords inside them are not read.
TOKEN_RE = re.compile(
    r"(?P<doc>/--.*?-/)"
    r"|(?P<moddoc>/-!.*?-/)"
    r"|(?P<comment>/-.*?-/)"
    r"|(?P<line>--[^\n]*)"
    r"|(?P<string>\"(?:\\.|[^\"\\])*\")"
    r"|(?P<export>^[ \t]*export\s+[^\s(]+\s*\([^)]*\))"
    r"|(?P<cmd>^[ \t]*(?:namespace|section|end|open|noncomputable[ \t]+section)\b[^\n]*)",
    re.S | re.M,
)
DECL_RE = re.compile(
    r"\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom"
    r"|irreducible_def|class\s+inductive)\s+"
    rf"(?P<name>{IDENT}(?:\.{IDENT})*)?"
)
OPEN_SKIP = {"scoped", "in", "hiding", "renaming", "Classical"}

FILE_EXTENSIONS = {"lean", "md", "py", "txt", "json", "jsonl", "toml", "yml", "yaml", "tsv",
                   "csv", "sh", "olean", "html", "bib", "pdf"}

# Tactics, which docstrings often name in backticks.
TACTICS = {
    "fun_prop", "norm_num", "field_simp", "simp_all", "simp_rw", "push_cast", "ring_nf",
    "exact_mod_cast", "norm_cast", "interval_cases", "linear_combination", "push_neg",
    "simp_arith", "decide", "positivity", "gcongr", "nlinarith", "linarith", "polyrith",
    "omega", "aesop", "grind", "bound", "continuity", "measurability", "fin_cases",
    "split_ifs", "rcases", "obtain", "refine", "calc", "conv", "abel", "ring", "simp",
    "simpa", "exact", "apply", "rw", "rwa", "unfold", "subst", "induction", "cases",
    "constructor", "use", "ext", "funext", "congr", "convert", "infer_instance",
    "change", "show_term", "scale_arith", "scale_grind", "set_option", "native_decide",
    "zify", "qify", "lift", "mono", "tauto", "itauto", "contrapose", "by_contra",
    "by_cases", "fconstructor", "norm_num1", "module", "match_scalars", "compute_degree",
}

KEYWORDS = {
    "fun", "let", "have", "show", "from", "by", "if", "then", "else", "match", "with",
    "do", "return", "where", "at", "in", "Type", "Sort", "Prop", "True", "False",
}


def namespaces_and_suffixes(names: set[str]) -> tuple[set[str], set[str]]:
    """The namespaces that `names` lie in, and the ends of `names` of up to four components."""
    namespaces: set[str] = set()
    suffixes: set[str] = set()
    for n in names:
        parts = n.split(".")
        for i in range(1, len(parts)):
            namespaces.add(".".join(parts[:i]))
        for i in range(max(0, len(parts) - 4), len(parts)):
            suffixes.add(".".join(parts[i:]))
    return namespaces, suffixes


def load_names(path: Path):
    names: set[str] = set()
    modules: set[str] = set()
    with path.open(encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if line.startswith("module "):
                modules.add(line[len("module "):])
            elif line:
                names.add(line)
    namespaces, suffixes = namespaces_and_suffixes(names)
    # Docstrings also name folders and modules by part of their path (`Places`, `Main.OddRank`).
    for m in modules:
        parts = m.split(".")
        for i in range(len(parts)):
            for j in range(i + 1, len(parts) + 1):
                namespaces.add(".".join(parts[i:j]))
    return names, namespaces, modules, suffixes


def worth_checking(tok: str) -> bool:
    """Whether a backticked string looks like a reference to a declaration.

    Single words without an underscore, a dot or a capital letter after the first character
    are mostly variables (`x`, `hπ`) or tactics (`simp`), and are skipped.
    """
    if not NAME_RE.fullmatch(tok) or tok in KEYWORDS or tok in TACTICS:
        return False
    if tok.rsplit(".", 1)[-1] in FILE_EXTENSIONS:
        return False
    # Placeholders such as `YYMM.NNNN`.
    if all(p.isupper() for p in tok.split(".")):
        return False
    # Notation with superscripts, such as `Ext¹` or `xᴴJx`.
    if re.search(r"[⁰¹²³⁴⁵⁶⁷⁸⁹ⁿᴴ]", tok):
        return False
    # Subscript notation such as `A_inf`, `deg_λ` or `mass_j`, with a short first part.
    if "." not in tok and tok.count("_") == 1 and len(tok.split("_")[0].strip("'")) <= 4:
        return False
    # Hypothesis names such as `hf_cont`, `h_agree` or `hπ_pos`.
    if re.fullmatch(r"h[^\W_]{0,3}_[\w']*", tok):
        return False
    if "." in tok:
        return True
    if "_" in tok.strip("_"):
        # Subscripted variables such as `z_w` or `δ_j` are not names.
        return any(len(p) > 2 for p in tok.split("_"))
    return len(tok) >= 4 and any(c.isupper() for c in tok)


class Checker:
    def __init__(self, names, namespaces, modules, suffixes):
        self.names, self.namespaces = names, namespaces
        self.modules, self.suffixes = modules, suffixes

    def add_names(self, names: set[str]) -> None:
        """Count `names` as existing too."""
        namespaces, suffixes = namespaces_and_suffixes(names)
        self.names |= names
        self.namespaces |= namespaces
        self.suffixes |= suffixes

    def exists(self, n: str) -> bool:
        return n in self.names or n in self.namespaces or n in self.modules

    def classify(self, tok: str, scopes: list[str]) -> str | None:
        """None if `tok` resolves, else "missing" or "out of scope"."""
        tok = tok.removeprefix("_root_.")
        # The end of a name, as in "the same name with `_of_isProfiniteRing`".
        if tok.startswith("_") and any(n.endswith(tok) for n in self.names):
            return None
        for s in scopes:
            if self.exists(f"{s}.{tok}" if s else tok):
                return None
        if "." in tok:
            head, rest = tok.split(".", 1)
            # `x.foo`: field notation on a variable (`D.errorUnit`, `q.out`), whose name may also be
            # a declaration somewhere. A capitalised head of several letters that names a
            # namespace (`Floors.HasLocalBounds`) is not a variable, so the name must resolve.
            head_is_namespace = (len(head) > 1 and head[0].isupper() and
                                 any(self.exists(f"{s}.{head}" if s else head) for s in scopes))
            if not head_is_namespace and (rest in self.suffixes or
                                          rest.split(".")[-1] in self.suffixes):
                return None
        return "out of scope" if tok in self.suffixes else "missing"


def prefixes(ns: str) -> list[str]:
    parts = ns.split(".") if ns else []
    return [".".join(parts[:i]) for i in range(len(parts), 0, -1)]


def update_stack(stack: list[list[str]], words: list[str]) -> None:
    """Enter or leave the namespace or section of a command; a section has no components."""
    if words[0] == "namespace" and len(words) > 1:
        stack.append(words[1].split("."))
    elif "section" in words[:2]:
        stack.append([])
    elif words[0] == "end" and stack:
        stack.pop()


def exported_names(path: Path) -> set[str]:
    """The aliases that `export` commands add: `New.b` for `export A (b)` in `namespace New`."""
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    stack: list[list[str]] = []
    names = set()
    for m in TOKEN_RE.finditer(text):
        if m.lastgroup == "cmd":
            update_stack(stack, m.group("cmd").split())
        elif m.lastgroup == "export":
            ns = [c for comps in stack for c in comps]
            exported = m.group("export").split("(", 1)[1].rstrip(")").split()
            names |= {".".join(ns + [n]) for n in exported}
    return names


def scan_file(path: Path, rel: str, checker: Checker):
    """The backticked names in docstrings of `path` that do not resolve, with their verdicts."""
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    stack: list[list[str]] = []
    opens: set[str] = set()
    found = []
    code = TOKEN_RE.sub(
        lambda m: m.group(0) if m.lastgroup in ("cmd", "export") else " ", text)
    code_words = set(NAME_RE.findall(code))

    def current_ns() -> str:
        return ".".join(c for comps in stack for c in comps)

    for m in TOKEN_RE.finditer(text):
        kind = m.lastgroup
        if kind in ("cmd", "export"):
            words = m.group(kind).split()
            update_stack(stack, words)
            if words[0] in ("open", "export"):
                ns = current_ns()
                for w in words[1:]:
                    if w in OPEN_SKIP or not NAME_RE.fullmatch(w):
                        if w == "in" or w.startswith("("):
                            break
                        continue
                    opens.add(w)
                    if ns:
                        opens.add(f"{ns}.{w}")
            continue
        if kind not in ("doc", "moddoc"):
            continue
        ns = current_ns()
        scopes = prefixes(ns)
        if kind == "doc":
            d = DECL_RE.match(text, m.end())
            if d and d.group("name"):
                full = f"{ns}.{d.group('name')}" if ns else d.group("name")
                scopes = prefixes(full.rsplit(".", 1)[0] if "." in full else "") + scopes
        scopes = scopes + sorted(opens) + [""]
        body = m.group(kind)
        line0 = text.count("\n", 0, m.start()) + 1
        for b in BACKTICK_RE.finditer(body):
            tok = b.group(1).strip()
            if not worth_checking(tok):
                continue
            # Local definitions, `let`s, bound variables and attributes used in this file.
            # A dotted name must occur whole: `Floors.HasLocalBounds` is not excused by a use of
            # `HasLocalBounds` in the code.
            if tok in code_words:
                continue
            verdict = checker.classify(tok, scopes)
            if verdict:
                line = line0 + body.count("\n", 0, b.start())
                found.append((rel, line, tok, verdict))
    return found


def load_nolints(path: Path) -> set[tuple[str, str]]:
    """The (file, name) pairs of the allowlist; lines starting with `--` are comments."""
    entries = set()
    if path.is_file():
        for line in path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line and not line.startswith("--"):
                rel, _, tok = line.partition(": ")
                entries.add((rel.strip(), tok.strip().strip("`")))
    return entries


def main() -> int:
    # The Windows console code page cannot encode most mathematical symbols.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("names", type=Path, help="file written by scripts/DocNamesDump.lean")
    ap.add_argument("--root", type=Path, default=Path("src"))
    ap.add_argument("--nolints", type=Path,
                    default=Path(__file__).resolve().parent / "nolints-doc-names.txt")
    args = ap.parse_args()

    checker = Checker(*load_names(args.names))
    paths = [p for sub in ("Lib", "New") for p in sorted((args.root / sub).rglob("*.lean"))]
    for path in paths:
        checker.add_names(exported_names(path))
    results = []
    for path in paths:
        rel = path.relative_to(args.root.parent).as_posix()
        results += [r for r in scan_file(path, rel, checker) if r[3] == "missing"]
    nolints = load_nolints(args.nolints)
    results = [r for r in results if (r[0], r[2]) not in nolints]
    for rel, line, tok, _ in results:
        print(f"{rel}:{line}: `{tok}` names nothing")
    print(f"{len(results)} reference(s) reported", file=sys.stderr)
    return 1 if results else 0


if __name__ == "__main__":
    raise SystemExit(main())
