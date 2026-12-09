# Every tournament on 3n − 3 vertices contains every oriented tree on n vertices (El Sahili 2004), in Lean 4

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-27.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The result is listed only because the Lean kernel checks it here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The theorem

Sumner's universal tournament conjecture says every tournament on 2n − 2 vertices contains every oriented tree on
n vertices. El Sahili (J. Combin. Theory Ser. B 92 (2004) 183–187) proved the bound 3n − 3.

```lean
open SimpleGraph Digraph

theorem SumnerUniversalTournamentConjecture.sumner_conjecture.variants.el_sahili (n : ℕ) (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 3 * n - 3) (hG : G.IsTournament) : Embeds D G
```

This statement and the definitions it uses (`Digraph.IsTournament`, `IsOrientation`, `Hom`, `IsOrientedTree`,
`Embeds`) are, token for token, those of google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean`, commit `ea8e3e19`, category research solved,
where the proof is `sorry`), in the same namespace and under the same `open` line. formal-conjectures is on another
Lean toolchain and cannot be imported, so the text is checked by script (`Palomar/comparator.json` (historically `sumner_fc_fidelity.py` at commit `a41c4affce`)). No
hypothesis.

Proof (`SumnerFC/`), following El Sahili's paper: median orders of tournaments (`MedianOrder.lean`); Proposition 1
and Corollary 1 for out-branchings in windows of length 2n − 2 (`Branching.lean`); Theorem 1 for well-rooted
oriented trees with b backward arcs and c backward components in windows of length 2n + 2(b − c)
(`Oriented.lean`); Corollary 2, the 3n − 3 bound for rooted trees, choosing the root that minimises b
(`Corollary2.lean`); and the glue from formal-conjectures' unrooted `IsOrientedTree` to rooted trees
(`TreeGlue.lean`). Two small gaps in the paper's argument are closed explicitly (see the comments in
`Oriented.lean` and `Corollary2.lean`).

The mathematics is El Sahili's; the formal proof is ours.

## Other Lean work we know of (searched 2026-11-26 and 2026-11-27)

| where | what it has |
|---|---|
| google-deepmind/formal-conjectures `Wikipedia/SumnerUniversalTournamentConjecture.lean` | the statement, proof `sorry`, no `formal_proof` link; an open pull request treats only the `sharp` variant |
| GuillaumeBAUD-coder/open-math-agents | a proof of the `sharp` variant; no `el_sahili` proof |
| GitHub code search (`el_sahili`, Lean) | formal-conjectures' file only |
| this package | formal-conjectures' exact statement, proved |

GitHub code search covers default branches only. "None found" is a search result with those limits, not proof that
nothing exists.

## What is in the package

The import closure of the result, 8 modules (1727 lines of Lean) under their original module names.
Only Mathlib (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`) is fetched at build time. Source commit: `f404e86f921a7e2658fc9e5ee24d52e2718de90e`.

## Verify it

At this submitted revision:

```
python3 check.py
```

It verifies every file listed in `MANIFEST.sha256` against the shipped bytes, runs `lake exe cache get` and
`lake build` (every module in the build closure), and runs `lake env lean AxiomAudit.lean`:

* `AxiomAudit.lean`: 56 `#print axioms` lines matching `AUDIT.txt`. PASS requires every listed declaration to
  report only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and the set of reported names to equal
  the set listed.
* `MANIFEST.sha256`: every shipped Lean source, audit, Palomar packaging, and Lake manifest/toolchain file hashes
  to the committed bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS. On Windows, clone with `git clone -c core.autocrlf=false`
(or rely on `.gitattributes`) so line endings match `MANIFEST.sha256`.

### Historical negative-control & statement-fidelity checks

The earlier planted-`sorry` test (`PlantedSorry.lean`), negative-control mutation suite (`controls/`), and standalone
fidelity script were executed at the historical pre-Palomar standalone commit `a41c4affce` of this repository. Those
intentionally failing Lean control files were removed when packaging this repository for Palomar Registry so the
submitted tree contains no planted `sorry` or broken control modules; in this revision, statement comparison against
the challenge declarations is mechanically checked via `Palomar/comparator.json` and `Palomar/Challenge.lean`.
