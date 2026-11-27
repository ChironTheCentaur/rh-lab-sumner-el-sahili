#!/usr/bin/env python3
"""Statement fidelity for SumnerFC against formal-conjectures.

    python3 -I controls/sumner_fc_fidelity.py FC_CHECKOUT [--self-test]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (the script refuses another commit).
Compares, after whitespace normalisation,
  * `IsTournament`, `IsOrientation`, `Hom`, the `→g` notation and the `CoeFun` instance (SumnerFC/Defs.lean vs
    FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean),
  * `IsOrientedTree`, `Embeds` and the `open` line (SumnerFC/Statement.lean vs
    FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean).
  * the statement of `sumner_conjecture.variants.el_sahili` (text before `:= by`; rung E5).
Exit 0 iff every item is equal. --self-test mutates one token in each of our items and requires each mutation to be
reported (set comparison of the failing items against the mutated ones).
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent
MAIN = ("SumnerFC/Statement.lean", "FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean")
DEFS = ("SumnerFC/Defs.lean", "FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean")

ITEMS = [  # (name, files, keyword, statement_only, mutation (old, new) inside our item)
    ("IsTournament", DEFS, "def IsTournament", False, ("¬ G.Adj v u", "G.Adj v u")),
    ("IsOrientation", DEFS, "def IsOrientation", False, ("D.Adj u v → H.Adj u v", "H.Adj u v → D.Adj u v")),
    ("Hom", DEFS, "structure Hom", False, ("D'.Adj (toFun u) (toFun v)", "D'.Adj (toFun v) (toFun u)")),
    ("notation", DEFS, "infixl:50", False, ("Digraph.Hom", "Digraph.Iso")),
    ("CoeFun", DEFS, "instance (D : Digraph V) (D' : Digraph W) : CoeFun", False, ("Hom.toFun", "Hom.invFun")),
    ("IsOrientedTree", MAIN, "def IsOrientedTree", False, ("T.IsTree", "T.Connected")),
    ("Embeds", MAIN, "def Embeds", False, ("Function.Injective f", "Function.Surjective f")),
    ("open_namespaces", MAIN, "open SimpleGraph Digraph", False, ("Digraph", "Finset")),
    ("el_sahili", MAIN, "theorem sumner_conjecture.variants.el_sahili", True,
     ("Fintype.card V = 3 * n - 3", "Fintype.card V = 3 * n - 2")),
]


def find_line(text, keyword):
    """Index of `keyword` at the start of a line (so a mention inside a docstring is never matched), or -1."""
    m = re.search(r"(?m)^" + re.escape(keyword), text)
    return m.start() if m else -1


def block(text, keyword, statement_only):
    i = find_line(text, keyword)
    if i < 0:
        return None
    rest = text[i:]
    if keyword.startswith("open "):
        return rest.split("\n", 1)[0].strip()
    end = re.search(r"\n\s*\n", rest)  # a declaration ends at the first blank line
    body = rest[: end.start()] if end else rest
    if statement_only:
        body = body.split(":= by")[0]
    return " ".join(body.split())


def compare(texts, fc):
    """texts: our file path -> text; fc: FC file path -> text."""
    bad = set()
    for name, (ours_f, fc_f), kw, stmt_only, _ in ITEMS:
        a = block(texts[ours_f], kw, stmt_only)
        b = block(fc[fc_f], kw, stmt_only)
        ok = a is not None and b is not None and a == b
        print(f"{'EQUAL' if ok else 'DIFFERENT'}  {name}")
        if not ok:
            bad.add(name)
    return bad


def main():
    fcdir = pathlib.Path(sys.argv[1])
    head = subprocess.run(["git", "-C", str(fcdir), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        print(f"FAIL: formal-conjectures checkout is at {head}, want {PIN}")
        return 1
    fc = {f: (fcdir / f).read_text() for f in (MAIN[1], DEFS[1])}
    ours = {f: (HERE / f).read_text() for f in (MAIN[0], DEFS[0])}
    bad = compare(ours, fc)
    if "--self-test" in sys.argv:
        caught = set()
        for name, (ours_f, _), kw, _, (old, new) in ITEMS:
            text = ours[ours_f]
            i = find_line(text, kw)
            seg_end = text.find("\n\n", i)
            seg = text[i:seg_end]
            m = seg.replace(old, new, 1)
            if i < 0 or m == seg:
                print(f"SELF-TEST BROKEN: no mutation site in {name}")
                return 1
            planted = dict(ours)
            planted[ours_f] = text[:i] + m + text[seg_end:]
            print(f"-- plant {name}")
            if name in compare(planted, fc):
                caught.add(name)
        want = {n for n, *_ in ITEMS}
        print(f"self-test: caught {sorted(caught)} want {sorted(want)}")
        if caught != want:
            print("FAIL: self-test")
            return 1
    print("FAIL" if bad else "PASS: every item equal to formal-conjectures " + PIN[:8])
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
