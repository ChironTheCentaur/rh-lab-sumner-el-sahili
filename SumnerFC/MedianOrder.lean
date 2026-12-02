module

public import SumnerFC.Defs
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Median orders of tournaments and the feedback property

A median order of a tournament is an ordering `v₀, …, v_{m-1}` of its vertices with the most forward arcs. Moving
`vᵢ` behind `vᵢ₊₁, …, vⱼ`, or `vⱼ` in front of `vᵢ, …, vⱼ₋₁`, cannot gain arcs, so (Havet–Thomassé 2000, property
(M2)):

* `vᵢ` beats at least half of `vᵢ₊₁, …, vⱼ`;
* `vⱼ` is beaten by at least half of `vᵢ, …, vⱼ₋₁`.

`IsLocalMedian G σ a b` states (M2) for a position map `σ : ℕ → V` on the window `[a, b)`; it passes to every
sub-window (`IsLocalMedian.mono`). `exists_localMedian` gives, for every finite tournament, an injective `σ` whose
window `[0, card V)` is a local median order and covers every vertex.

The list part (`fwd`, `fwd_append_perm`, `fwd_move`) is the one of `GraphClassics.SecondNeighbourhood`.
-/

open Finset

namespace SumnerFC

section Lists

variable {V : Type*} (R : V → V → Prop) [DecidableRel R]

/-- The number of forward arcs of an ordering. -/
def fwd : List V → ℕ
  | [] => 0
  | a :: l => l.countP (fun z => R a z) + fwd l

variable {R}

lemma fwd_append_perm (A : List V) {L₁ L₂ : List V} (h : L₁.Perm L₂) :
    fwd R (A ++ L₁) + fwd R L₂ = fwd R (A ++ L₂) + fwd R L₁ := by
  induction A with
  | nil => simp only [List.nil_append]; omega
  | cons a A ih =>
    simp only [List.cons_append, fwd, List.countP_append, h.countP_eq]
    omega

lemma fwd_move (m C : List V) (y : V) :
    fwd R (m ++ y :: C) = fwd R (m ++ C) + C.countP (fun z => R y z) +
      m.countP (fun z => R z y) := by
  induction m with
  | nil => simp [fwd]; omega
  | cons a m ih =>
    simp only [List.cons_append, fwd, List.countP_append, List.countP_cons, ih]
    split_ifs <;> simp_all <;> omega

/-- In an ordering with the most forward arcs, `y` is beaten by at least as many vertices of a block `m` just in
front of it as it beats. -/
lemma feedback_left {l : List V} (hmax : ∀ l' : List V, l'.Perm l → fwd R l' ≤ fwd R l)
    (A m : List V) (y : V) (C : List V) (hl : l = A ++ m ++ y :: C) :
    m.countP (fun z => R y z) ≤ m.countP (fun z => R z y) := by
  have hperm : (A ++ y :: (m ++ C)).Perm l := by
    rw [hl, List.append_assoc]
    exact List.Perm.append_left A (List.perm_middle.symm.trans (by simp))
  have h1 := hmax _ hperm
  have h2 := fwd_append_perm (R := R) A (L₁ := m ++ y :: C) (L₂ := y :: (m ++ C))
    List.perm_middle
  rw [hl, List.append_assoc] at h1
  have h3 := fwd_move (R := R) m C y
  simp only [fwd, List.countP_append] at h2
  omega

/-- In an ordering with the most forward arcs, `y` beats at least as many vertices of a block `m` just behind it as
it is beaten by. -/
lemma feedback_right {l : List V} (hmax : ∀ l' : List V, l'.Perm l → fwd R l' ≤ fwd R l)
    (A : List V) (y : V) (m C : List V) (hl : l = A ++ y :: (m ++ C)) :
    m.countP (fun z => R z y) ≤ m.countP (fun z => R y z) := by
  have hperm : (A ++ (m ++ y :: C)).Perm l := by
    rw [hl]
    exact List.Perm.append_left A List.perm_middle
  have h1 := hmax _ hperm
  have h2 := fwd_append_perm (R := R) A (L₁ := m ++ y :: C) (L₂ := y :: (m ++ C))
    List.perm_middle
  rw [hl] at h1
  have h3 := fwd_move (R := R) m C y
  simp only [fwd, List.countP_append] at h2
  omega

end Lists

section Window

variable {V : Type*} [Inhabited V]

lemma getD_eq {l : List V} {k : ℕ} (hk : k < l.length) : l.getD k default = l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- The count of a predicate over the block `l[i], …, l[j-1]` is the count over the positions `[i, j)`. -/
lemma countP_drop_take (l : List V) (p : V → Bool) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l.length) :
    ((l.take j).drop i).countP p = #((Ico i j).filter (fun k => p (l.getD k default) = true)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hjl : j < l.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some,
      List.drop_append_of_le_length (by simp; omega), List.countP_append, ih (by omega),
      Nat.Ico_succ_right_eq_insert_Ico hij, Finset.filter_insert]
    have hjn : j ∉ (Ico i j).filter (fun k => p (l.getD k default) = true) := by simp
    simp only [getD_eq hjl, List.countP_singleton]
    split_ifs with h <;> simp [h, Finset.card_insert_of_notMem hjn]

end Window

variable {V : Type*} (G : Digraph V) [DecidableRel G.Adj]

/-- Property (M2) of Havet and Thomassé on the window `[a, b)` of a position map `σ`. -/
def IsLocalMedian (σ : ℕ → V) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i → i < j → j < b →
    j - i ≤ 2 * #((Ioc i j).filter (fun k => G.Adj (σ i) (σ k))) ∧
    j - i ≤ 2 * #((Ico i j).filter (fun k => G.Adj (σ k) (σ j)))

variable {G}

lemma IsLocalMedian.mono {σ : ℕ → V} {a b a' b' : ℕ} (h : IsLocalMedian G σ a b) (ha : a ≤ a')
    (hb : b' ≤ b) : IsLocalMedian G σ a' b' :=
  fun i j hi hij hj => h i j (ha.trans hi) hij (lt_of_lt_of_le hj hb)

/-- Every finite tournament has a local median order covering all its vertices. -/
theorem exists_localMedian [Fintype V] [DecidableEq V] [Inhabited V] (hG : G.IsTournament) :
    ∃ σ : ℕ → V, Set.InjOn σ (Set.Iio (Fintype.card V)) ∧
      (∀ v, ∃ k < Fintype.card V, σ k = v) ∧ IsLocalMedian G σ 0 (Fintype.card V) := by
  classical
  let R : V → V → Prop := fun x y => G.Adj x y
  let P := (univ : Finset V).toList.permutations.toFinset
  have hP : P.Nonempty := ⟨_, List.mem_toFinset.2 (List.mem_permutations.2 (List.Perm.refl _))⟩
  obtain ⟨l, hl, hmax⟩ := exists_max_image P (fwd R) hP
  have hperm : l.Perm (univ : Finset V).toList := List.mem_permutations.1 (List.mem_toFinset.1 hl)
  have hmax' : ∀ l' : List V, l'.Perm l → fwd R l' ≤ fwd R l := fun l' hl' =>
    hmax l' (List.mem_toFinset.2 (List.mem_permutations.2 (hl'.trans hperm)))
  have hnd : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hlen : l.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  refine ⟨fun k => l.getD k default, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Iio] at hx hy
    rw [← hlen] at hx hy
    simp only [getD_eq hx, getD_eq hy] at hxy
    exact (hnd.getElem_inj_iff).1 hxy
  · intro v
    have hv : v ∈ l := hperm.mem_iff.2 (Finset.mem_toList.2 (mem_univ v))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    exact ⟨k, hlen ▸ hk, getD_eq hk⟩
  · intro i j _ hij hj
    rw [← hlen] at hj
    have hi : i < l.length := hij.trans hj
    -- the two blocks, and the tournament identity `beats + beaten = length` on each
    have hsplit_left : l = l.take i ++ (l.take j).drop i ++ l[j] :: l.drop (j + 1) := by
      conv_lhs => rw [← List.take_append_drop (j + 1) l]
      rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
      conv_lhs => rw [← List.take_append_drop i (l.take j)]
      rw [List.take_take, min_eq_left hij.le]
      simp
    have hsplit_right : l = l.take i ++ l[i] :: (((l.take (j + 1)).drop (i + 1)) ++ l.drop (j + 1)) := by
      conv_lhs => rw [← List.take_append_drop (j + 1) l]
      conv_lhs => rw [← List.take_append_drop i (l.take (j + 1))]
      rw [List.take_take, min_eq_left (by omega), List.drop_eq_getElem_cons (by simp; omega)]
      simp [List.getElem_take]
    have hsum : ∀ (y : V) (m : List V), y ∉ m →
        m.countP (fun z => R y z) + m.countP (fun z => R z y) = m.length := by
      intro y m hym
      induction m with
      | nil => simp
      | cons a m ih =>
        have hay : a ≠ y := fun h => hym (h ▸ List.mem_cons_self)
        have := ih (fun h => hym (List.mem_cons_of_mem _ h))
        have htour := hG.2 y a (Ne.symm hay)
        rw [List.countP_cons, List.countP_cons, List.length_cons]
        by_cases hya : R y a
        · have hay' : ¬ R a y := htour.1 hya
          simp only [hya, hay', decide_true, decide_false, ite_true]
          simp only [Bool.false_eq_true, ite_false]
          omega
        · have hay' : R a y := by by_contra h; exact hya (htour.2 h)
          simp only [hya, hay', decide_true, decide_false, ite_true]
          simp only [Bool.false_eq_true, ite_false]
          omega
    constructor
    · -- `l[i]` beats at least half of the positions `(i, j]`
      set m := (l.take (j + 1)).drop (i + 1)
      have hfb := feedback_right hmax' _ _ m _ hsplit_right
      have hym : l[i] ∉ m := by
        intro hm
        have hnd' := hsplit_right ▸ hnd
        rw [List.nodup_append] at hnd'
        exact (List.nodup_cons.1 hnd'.2.1).1 (List.mem_append_left _ hm)
      have hs := hsum _ _ hym
      have hmlen : m.length = j - i := by simp [m]; omega
      have hc := countP_drop_take l (fun z => decide (R l[i] z)) (i := i + 1) (j := j + 1) (by omega)
        (by omega)
      have hIoc : Ioc i j = Ico (i + 1) (j + 1) := by ext; simp only [mem_Ioc, mem_Ico]; omega
      rw [hIoc]
      have hσi : l.getD i default = l[i] := getD_eq hi
      simp only [hσi]
      simp only [m] at hc hfb hs hmlen
      have : #((Ico (i + 1) (j + 1)).filter (fun k => G.Adj l[i] (l.getD k default))) =
          ((l.take (j + 1)).drop (i + 1)).countP (fun z => R l[i] z) := by
        rw [hc]; simp [R]
      omega
    · -- `l[j]` is beaten by at least half of the positions `[i, j)`
      set m := (l.take j).drop i
      have hfb := feedback_left hmax' _ m _ _ hsplit_left
      have hym : l[j] ∉ m := by
        intro hm
        have hnd' := hsplit_left ▸ hnd
        rw [List.nodup_append] at hnd'
        exact hnd'.2.2 _ (List.mem_append_right _ hm) _ List.mem_cons_self rfl
      have hs := hsum _ _ hym
      have hmlen : m.length = j - i := by simp [m]; omega
      have hc := countP_drop_take l (fun z => decide (R z l[j])) (i := i) (j := j) hij.le hj.le
      have hσj : l.getD j default = l[j] := getD_eq hj
      simp only [hσj]
      simp only [m] at hc hfb hs hmlen
      have : #((Ico i j).filter (fun k => G.Adj (l.getD k default) l[j])) =
          ((l.take j).drop i).countP (fun z => R z l[j]) := by
        rw [hc]; simp [R]
      omega

end SumnerFC

end
