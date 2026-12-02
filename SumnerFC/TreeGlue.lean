module

public import SumnerFC.Corollary2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# From formal-conjectures' oriented trees to `OutTree`: rung E5

formal-conjectures states an oriented tree as `∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T`. This file roots
the tree `T` at any vertex `r` and builds the `OutTree` of Corollary 2 on the whole vertex set:

* `pathTo x` is the unique path from `x` to `r` (trees have unique paths);
* `par x` is its second vertex (`r` for `x = r`), `rk x` is its length;
* `pathTo_eq_cons`: for `x ≠ r` the path is the edge `x — par x` followed by `pathTo (par x)`, so `rk` drops;
* `adj_eq_par`: every tree edge is a parent edge, `T.Adj u v → u = par v ∨ v = par u` (path uniqueness);
* `embeds_of_isTree`: Corollary 2 at this root, read back as an injective digraph homomorphism.

No distance function is used: the rank is the length of the unique path, and the only tree fact is path uniqueness.
-/

open Finset

namespace SumnerFC

namespace TreeRoot

variable {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W)

/-- The unique path from `x` to the root `r`. -/
noncomputable def pathTo (x : W) : T.Walk x r := (hT.existsUnique_path x r).exists.choose

lemma pathTo_isPath (x : W) : (pathTo hT r x).IsPath := (hT.existsUnique_path x r).exists.choose_spec

lemma eq_pathTo {x : W} (p : T.Walk x r) (hp : p.IsPath) : p = pathTo hT r x :=
  (hT.existsUnique_path x r).unique hp (pathTo_isPath hT r x)

/-- The parent: the second vertex of the path to the root (`r` itself at the root). -/
noncomputable def par (x : W) : W := (pathTo hT r x).getVert 1

/-- The rank: the length of the path to the root. -/
noncomputable def rk (x : W) : ℕ := (pathTo hT r x).length

lemma pathTo_eq_cons {x : W} (hx : x ≠ r) :
    ∃ h : T.Adj x (par hT r x), pathTo hT r x = SimpleGraph.Walk.cons h (pathTo hT r (par hT r x)) := by
  unfold par
  have hp := pathTo_isPath hT r x
  have key : ∀ p : T.Walk x r, p.IsPath → p = pathTo hT r x →
      ∃ h : T.Adj x (p.getVert 1), p = SimpleGraph.Walk.cons h (pathTo hT r (p.getVert 1)) := by
    intro p hp _
    cases p with
    | nil => exact absurd rfl hx
    | @cons _ y _ h q =>
      have e1 : (SimpleGraph.Walk.cons h q).getVert 1 = y := by simp
      rw [e1]
      exact ⟨h, congrArg _ (eq_pathTo hT r q hp.of_cons)⟩
  obtain ⟨h, e⟩ := key _ hp rfl
  exact ⟨h, e⟩

lemma par_root : par hT r r = r := by
  unfold par
  have : pathTo hT r r = SimpleGraph.Walk.nil := (eq_pathTo hT r _ SimpleGraph.Walk.IsPath.nil).symm
  rw [this]
  simp

lemma rk_par_lt {x : W} (hx : x ≠ r) : rk hT r (par hT r x) < rk hT r x := by
  obtain ⟨h, e⟩ := pathTo_eq_cons hT r hx
  unfold rk
  conv_rhs => rw [e]
  simp

/-- Every edge of the tree is a parent edge. -/
lemma adj_eq_par {u v : W} (huv : T.Adj u v) : u = par hT r v ∨ v = par hT r u := by
  classical
  by_cases hu : u ∈ (pathTo hT r v).support
  · left
    have hp := pathTo_isPath hT r v
    have hq : ((pathTo hT r v).takeUntil u hu).IsPath := hp.takeUntil hu
    have hsingle : (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil : T.Walk v u).IsPath :=
      SimpleGraph.Walk.IsPath.nil.cons (by simpa using huv.ne.symm)
    have hqe : (pathTo hT r v).takeUntil u hu = SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil :=
      (hT.existsUnique_path v u).unique hq hsingle
    have hspec := (pathTo hT r v).take_spec hu
    unfold par
    rw [← hspec]
    rw [hqe]
    simp
  · right
    have hp : (SimpleGraph.Walk.cons huv (pathTo hT r v)).IsPath :=
      (pathTo_isPath hT r v).cons hu
    have he := eq_pathTo hT r _ hp
    unfold par
    rw [← he]
    simp

variable [Fintype W] [DecidableEq W]

/-- The `OutTree` on all of `W`, rooted at `r`. -/
noncomputable def outTree : OutTree W where
  T := univ
  r := r
  par := par hT r
  rk := rk hT r
  root_mem := mem_univ r
  par_root := par_root hT r
  par_mem := fun _ _ => mem_univ _
  rk_lt := fun _ _ hx => rk_par_lt hT r hx

end TreeRoot

open TreeRoot in
/-- **E5.** An orientation `D` of a tree on `n ≥ 2` vertices embeds in every tournament on at least `3n − 3`
vertices: Corollary 2 at any root, read back as an injective digraph homomorphism. -/
theorem embeds_of_isTree {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hor : D.IsOrientation T) (hn : 2 ≤ Fintype.card W)
    {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : 3 * Fintype.card W - 3 ≤ Fintype.card V) (hG : G.IsTournament) :
    ∃ f : D →g G, Function.Injective f := by
  have hne : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨r⟩ := hne
  set A := outTree hT r with hA
  have hAT : A.T = univ := rfl
  have horient : A.IsOrient D.Adj := by
    intro x _ hx
    obtain ⟨h, _⟩ := pathTo_eq_cons hT r hx
    exact hor.2 _ _ h.symm
  have hcard : #A.T = Fintype.card W := by rw [hAT, card_univ]
  obtain ⟨g, hinj, hg⟩ :=
    A.exists_realizes hG D.Adj horient (by rw [hcard]; exact hn) (by rw [hcard]; exact hV)
  refine ⟨⟨g, fun {u v} huv => ?_⟩, ?_⟩
  · rcases adj_eq_par hT r (hor.1 u v huv) with e | e
    · have hv : v ≠ r := by
        rintro rfl
        rw [par_root] at e
        subst e
        exact (hor.1 _ _ huv).ne rfl
      have := (hg v (mem_univ v) hv).1
      change D.Adj (par hT r v) v → G.Adj (g (par hT r v)) (g v) at this
      rw [← e] at this
      exact this huv
    · have hu : u ≠ r := by
        rintro rfl
        rw [par_root] at e
        subst e
        exact (hor.1 _ _ huv).ne rfl
      have := (hg u (mem_univ u) hu).2
      change D.Adj u (par hT r u) → G.Adj (g u) (g (par hT r u)) at this
      rw [← e] at this
      exact this huv
  · intro x y hxy
    exact hinj (by simp [hAT]) (by simp [hAT]) hxy

end SumnerFC

end
