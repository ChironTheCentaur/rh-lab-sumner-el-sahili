module

public import SumnerFC.Defs
public import SumnerFC.TreeGlue
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# `IsOrientedTree` and `Embeds`, copied from formal-conjectures

Verbatim from google-deepmind/formal-conjectures `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean`
(commit pinned in `controls/sumner_fc_fidelity.py`), with the same `open` line and namespace. The theorem
`sumner_conjecture.variants.el_sahili` is stated token for token as in formal-conjectures (its `@[category]`
attribute is formal-conjectures' own and is left out); the proof is `SumnerFC.embeds_of_isTree` (rung E5).
-/

open SimpleGraph Digraph

namespace SumnerUniversalTournamentConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

/--
**El Sahili (2004): tournaments on $3n - 3$ vertices suffice.**

Every tournament on $3n - 3$ vertices contains every oriented tree on $n \ge 2$ vertices,
improving the bound $12n$ of Häggkvist and Thomason [HT91].

*Reference:* [ES04].
-/
theorem sumner_conjecture.variants.el_sahili (n : ℕ) (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 3 * n - 3) (hG : G.IsTournament) : Embeds D G := by
  obtain ⟨T, hT, hor⟩ := hD
  subst hW
  exact SumnerFC.embeds_of_isTree D hT hor hn G hV.ge hG

end SumnerUniversalTournamentConjecture

end
