module

public import SumnerFC.Branching

@[expose] public section

/-!
# El Sahili's Theorem 1: well-rooted oriented trees in median orders

El Sahili, *Trees in tournaments*, JCTB 92 (2004) 183–187, Theorem 1.

An oriented tree is given as an `OutTree` (parent pointers, rank growing away from the root) together with an arc
direction `fwd : α → Bool` on the non-root nodes: `fwd x = true` is the arc `par x → x`, `fwd x = false` the arc
`x → par x`. It is *well-rooted* when every child of the root is forward (the root is a source).

* `bwd A fwd`: the backward non-root nodes (`b` = their number, the backward arcs).
* `tops A fwd`: the tops of the backward components, i.e. the forward non-root nodes with a backward child
  (`c` = their number). Each backward component has exactly one top, which is never the root (the root is a source).

`OutTree.exists_mEmbedding_oriented` is Theorem 1: a well-rooted oriented tree on `n` nodes has an M-embedding into
every window of length `w = 2n + 2(b − c)` (stated as `w + 2c = 2n + 2b`, so no subtraction is truncated) of an
injective position map satisfying the first half of (M2), in a tournament.

The proof follows the paper, with gap 1 of `PLAN.md` closed: when no forward leaf exists, the backward component
peeled off is the one whose top `y` has **maximal rank**; then everything below `y` is backward (`below_bwd`), so the
subtree at `y` is exactly that component, an in-branching, and removing it leaves a tree (`cut`).
-/

open Finset

namespace SumnerFC

namespace OutTree

variable {α : Type*}

/-! ### Iterated parents and subtrees -/

lemma iterate_par_mem (A : OutTree α) : ∀ (k : ℕ) {z : α}, z ∈ A.T → A.par^[k] z ∈ A.T := by
  intro k
  induction k with
  | zero => intro z hz; exact hz
  | succ k ih => intro z hz; rw [Function.iterate_succ_apply]; exact ih (A.par_mem z hz)

lemma iterate_par_root (A : OutTree α) : ∀ k : ℕ, A.par^[k] A.r = A.r := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, A.par_root, ih]

/-- Going up at least one step from `z` and landing on a non-root node `y` strictly lowers the rank. -/
lemma rk_iterate_lt (A : OutTree α) {y : α} (hy : y ≠ A.r) :
    ∀ (k : ℕ) (z : α), z ∈ A.T → A.par^[k + 1] z = y → A.rk y < A.rk z := by
  intro k
  induction k with
  | zero =>
    intro z hz h
    have hzr : z ≠ A.r := by
      rintro rfl; rw [iterate_par_root] at h; exact hy h.symm
    rw [zero_add, Function.iterate_one] at h
    rw [← h]; exact A.rk_lt z hz hzr
  | succ k ih =>
    intro z hz h
    have hzr : z ≠ A.r := by
      rintro rfl; rw [iterate_par_root] at h; exact hy h.symm
    rw [Function.iterate_succ_apply] at h
    have h1 := ih (A.par z) (A.par_mem z hz) h
    have h2 := A.rk_lt z hz hzr
    omega

/-- The nodes at or below `y`. -/
noncomputable def below (A : OutTree α) (y : α) : Finset α :=
  @Finset.filter α (fun z => ∃ k, A.par^[k] z = y) (Classical.decPred _) A.T

lemma mem_below {A : OutTree α} {y z : α} : z ∈ A.below y ↔ z ∈ A.T ∧ ∃ k, A.par^[k] z = y := by
  exact @mem_filter α (fun z => ∃ k, A.par^[k] z = y) (Classical.decPred _) A.T z

lemma below_subset (A : OutTree α) (y : α) : A.below y ⊆ A.T := fun _ hz => (mem_below.1 hz).1

lemma self_mem_below {A : OutTree α} {y : α} (hy : y ∈ A.T) : y ∈ A.below y := mem_below.2 ⟨hy, 0, rfl⟩

lemma root_notMem_below {A : OutTree α} {y : α} (hyr : y ≠ A.r) : A.r ∉ A.below y := by
  intro h
  obtain ⟨_, k, hk⟩ := mem_below.1 h
  rw [iterate_par_root] at hk
  exact hyr hk.symm

/-- A node whose parent is at or below `y` is itself below `y`. -/
lemma mem_below_of_par {A : OutTree α} {y x : α} (hx : x ∈ A.T) (h : A.par x ∈ A.below y) :
    x ∈ A.below y := by
  obtain ⟨_, k, hk⟩ := mem_below.1 h
  exact mem_below.2 ⟨hx, k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

lemma par_mem_below {A : OutTree α} {y z : α} (hz : z ∈ A.below y) (hzy : z ≠ y) :
    A.par z ∈ A.below y := by
  obtain ⟨hzT, k, hk⟩ := mem_below.1 hz
  cases k with
  | zero => exact absurd hk hzy
  | succ k =>
    exact mem_below.2 ⟨A.par_mem z hzT, k, by rwa [Function.iterate_succ_apply] at hk⟩

lemma rk_lt_of_mem_below {A : OutTree α} {y z : α} (hyr : y ≠ A.r) (hz : z ∈ A.below y) (hzy : z ≠ y) :
    A.rk y < A.rk z := by
  obtain ⟨hzT, k, hk⟩ := mem_below.1 hz
  cases k with
  | zero => exact absurd hk hzy
  | succ k => exact A.rk_iterate_lt hyr k z hzT hk

lemma par_notMem_below {A : OutTree α} {y : α} (hy : y ∈ A.T) (hyr : y ≠ A.r) : A.par y ∉ A.below y := by
  intro h
  obtain ⟨_, k, hk⟩ := mem_below.1 h
  have : A.par^[k + 1] y = y := by rw [Function.iterate_succ_apply]; exact hk
  have := A.rk_iterate_lt hyr k y hy this
  omega

variable [DecidableEq α]

/-- The subtree at a non-root node `y`, rooted at `y`. -/
noncomputable def subtree (A : OutTree α) (y : α) (hy : y ∈ A.T) (hyr : y ≠ A.r) : OutTree α where
  T := A.below y
  r := y
  par := fun z => if z = y then y else A.par z
  rk := A.rk
  root_mem := self_mem_below hy
  par_root := ite_eq_left rfl
  par_mem := by
    intro z hz
    by_cases hzy : z = y
    · simp only [ite_eq_left hzy]; exact self_mem_below hy
    · simp only [ite_eq_right hzy]; exact par_mem_below hz hzy
  rk_lt := by
    intro z hz hzy
    obtain ⟨hzT, _, _⟩ := mem_below.1 hz
    have hzr : z ≠ A.r := fun h => root_notMem_below hyr (h ▸ hz)
    show A.rk (if z = y then y else A.par z) < A.rk z
    rw [ite_eq_right hzy]
    exact A.rk_lt z hzT hzr

/-- The tree with the subtree at a non-root node `y` removed. -/
noncomputable def cut (A : OutTree α) (y : α) (hyr : y ≠ A.r) : OutTree α where
  T := A.T.filter (· ∉ A.below y)
  r := A.r
  par := A.par
  rk := A.rk
  root_mem := mem_filter.2 ⟨A.root_mem, root_notMem_below hyr⟩
  par_root := A.par_root
  par_mem := by
    intro x hx
    obtain ⟨hxT, hxB⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨A.par_mem x hxT, fun h => hxB (mem_below_of_par hxT h)⟩
  rk_lt := fun x hx hxr => A.rk_lt x (mem_filter.1 hx).1 hxr

/-! ### Backward arcs and backward components -/

/-- The backward non-root nodes (arc `x → par x`). -/
def bwd (A : OutTree α) (fwd : α → Bool) : Finset α :=
  A.T.filter (fun x => x ≠ A.r ∧ fwd x = false)

/-- The tops of the backward components: forward non-root nodes with a backward child. -/
def tops (A : OutTree α) (fwd : α → Bool) : Finset α :=
  A.T.filter (fun y => y ≠ A.r ∧ fwd y = true ∧ ∃ z ∈ A.T, z ≠ A.r ∧ A.par z = y ∧ fwd z = false)

/-- `c ≤ b`: every top is the parent of a backward node. -/
lemma card_tops_le (A : OutTree α) (fwd : α → Bool) : #(A.tops fwd) ≤ #(A.bwd fwd) := by
  have : A.tops fwd ⊆ (A.bwd fwd).image A.par := by
    intro y hy
    obtain ⟨_, _, _, z, hzT, hzr, hpz, hfz⟩ := mem_filter.1 hy
    exact mem_image.2 ⟨z, mem_filter.2 ⟨hzT, hzr, hfz⟩, hpz⟩
  exact (card_le_card this).trans card_image_le

/-- In a well-rooted tree, a backward node of least rank hangs from a top. -/
lemma tops_nonempty (A : OutTree α) (fwd : α → Bool)
    (hsrc : ∀ x ∈ A.T, x ≠ A.r → A.par x = A.r → fwd x = true) (hb : (A.bwd fwd).Nonempty) :
    (A.tops fwd).Nonempty := by
  obtain ⟨z, hz, hmin⟩ := exists_min_image (A.bwd fwd) A.rk hb
  obtain ⟨hzT, hzr, hfz⟩ := mem_filter.1 hz
  have hpr : A.par z ≠ A.r := fun h => by rw [hsrc z hzT hzr h] at hfz; exact Bool.noConfusion hfz
  have hpT := A.par_mem z hzT
  have hfp : fwd (A.par z) = true := by
    by_contra h
    have := hmin (A.par z) (mem_filter.2 ⟨hpT, hpr, by simpa using h⟩)
    have := A.rk_lt z hzT hzr
    omega
  exact ⟨A.par z, mem_filter.2 ⟨hpT, hpr, hfp, z, hzT, hzr, rfl, hfz⟩⟩

/-- **Gap 1.** If no forward node is a leaf and `y` is a top of maximal rank, every node strictly below `y` is
backward: the subtree at `y` is exactly the backward component of `y`. -/
lemma below_bwd (A : OutTree α) (fwd : α → Bool)
    (hnoleaf : ∀ u ∈ A.T, u ≠ A.r → fwd u = true → ∃ x ∈ A.T, x ≠ A.r ∧ A.par x = u)
    {y : α} (hy : y ∈ A.tops fwd) (hmax : ∀ t ∈ A.tops fwd, A.rk t ≤ A.rk y) :
    ∀ z ∈ A.below y, z ≠ y → fwd z = false := by
  have hyr : y ≠ A.r := (mem_filter.1 hy).2.1
  by_contra hcon
  push Not at hcon
  set F := (A.below y).filter (fun z => z ≠ y ∧ fwd z = true)
  have hF : F.Nonempty := by
    obtain ⟨z, hz, hzy, hfz⟩ := hcon
    exact ⟨z, mem_filter.2 ⟨hz, hzy, by simpa using hfz⟩⟩
  obtain ⟨u, hu, humax⟩ := exists_max_image F A.rk hF
  obtain ⟨huB, huy, hfu⟩ := mem_filter.1 hu
  have huT := A.below_subset y huB
  have hur : u ≠ A.r := fun h => root_notMem_below hyr (h ▸ huB)
  have hyu := rk_lt_of_mem_below hyr huB huy
  obtain ⟨x, hxT, hxr, hpx⟩ := hnoleaf u huT hur hfu
  have hxB : x ∈ A.below y := mem_below_of_par hxT (by rw [hpx]; exact huB)
  have hux : A.rk u < A.rk x := hpx ▸ A.rk_lt x hxT hxr
  have hxy : x ≠ y := by rintro rfl; omega
  cases hfx : fwd x with
  | true =>
    have := humax x (mem_filter.2 ⟨hxB, hxy, hfx⟩)
    omega
  | false =>
    have := hmax u (mem_filter.2 ⟨huT, hur, hfu, x, hxT, hxr, hpx, hfx⟩)
    omega

end OutTree

/-! ### Theorem 1 -/

variable {V : Type*} {G : Digraph V} [DecidableRel G.Adj] {σ : ℕ → V}

lemma isMSet_zero_two : IsMSet {0} 2 := by
  refine ⟨by simp, fun k hk => ?_⟩
  have h0 : ({0} : Finset ℕ).filter (fun q => k ≤ q) = ∅ := by
    rw [filter_eq_empty_iff]; intro q hq; rw [mem_singleton.1 hq]; omega
  rw [h0, card_empty]; omega

namespace OutTree

variable {α : Type*} [DecidableEq α]

/-- **Theorem 1** (El Sahili). A well-rooted oriented tree on `n` nodes, with `b` backward arcs and `c` backward
components, has an M-embedding into the window `[0, w)`, `w = 2n + 2(b − c)`, of any position map that is injective
on the window and satisfies the first half of (M2) there, in a tournament. Arcs are mapped onto arcs in their own
direction. -/
theorem exists_mEmbedding_oriented (hG : G.IsTournament) :
    ∀ (n : ℕ) (A : OutTree α) (fwd : α → Bool), #A.T = n →
      (∀ x ∈ A.T, x ≠ A.r → A.par x = A.r → fwd x = true) →
      ∀ w, w + 2 * #(A.tops fwd) = 2 * n + 2 * #(A.bwd fwd) →
        IsOutMedian G σ w → Set.InjOn σ (Set.Iio w) →
        ∃ f : α → ℕ, Set.InjOn f A.T ∧
          (∀ x ∈ A.T, x ≠ A.r →
            (fwd x = true → G.Adj (σ (f (A.par x))) (σ (f x))) ∧
            (fwd x = false → G.Adj (σ (f x)) (σ (f (A.par x))))) ∧
          IsMSet (A.T.image f) w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A fwd hn hsrc w hw hσ hinj
  have hcb := A.card_tops_le fwd
  by_cases hleaf : ∃ y ∈ A.T, y ≠ A.r ∧ fwd y = true ∧ ∀ x ∈ A.T, x ≠ A.r → A.par x ≠ y
  · ------------------------------------------------------------------ a forward leaf: Proposition 1
    obtain ⟨y, hyT, hyr, hfy, hy⟩ := hleaf
    set A' := A.eraseLeaf y hyr hy with hA'
    have hT' : A'.T = A.T.erase y := rfl
    have hr' : A'.r = A.r := rfl
    have hp' : A'.par = A.par := rfl
    have hn2 : 2 ≤ n := by
      rw [← hn]
      have : ({A.r, y} : Finset α) ⊆ A.T := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact A.root_mem
        · rw [mem_singleton.1 hz]; exact hyT
      have := card_le_card this
      rwa [card_pair (Ne.symm hyr)] at this
    have hcard' : #A'.T = n - 1 := by rw [hT', card_erase_of_mem hyT, hn]
    have hbwd : A'.bwd fwd = A.bwd fwd := by
      ext z
      simp only [bwd, hT', hr', mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hz⟩, h⟩; exact ⟨hz, h⟩
      · rintro ⟨hz, hzr, hfz⟩
        exact ⟨⟨fun h => by rw [h, hfy] at hfz; exact Bool.noConfusion hfz, hz⟩, hzr, hfz⟩
    have htops : A'.tops fwd = A.tops fwd := by
      ext z
      simp only [tops, hT', hr', hp', mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hz⟩, hzr, hfz, u, ⟨_, hu⟩, hur, hpu, hfu⟩
        exact ⟨hz, hzr, hfz, u, hu, hur, hpu, hfu⟩
      · rintro ⟨hz, hzr, hfz, u, hu, hur, hpu, hfu⟩
        refine ⟨⟨?_, hz⟩, hzr, hfz, u, ⟨?_, hu⟩, hur, hpu, hfu⟩
        · rintro rfl; exact hy u hu hur hpu
        · rintro rfl; rw [hfy] at hfu; exact Bool.noConfusion hfu
    have hw2 : 2 ≤ w := by omega
    obtain ⟨f, hfinj, hfarc, hM⟩ := ih (n - 1) (by omega) A' fwd hcard'
      (fun x hx hxr hpx => hsrc x (mem_of_mem_erase hx) hxr hpx) (w - 2)
      (by rw [hbwd, htops]; omega) (hσ.mono (by omega)) (hinj.mono (Set.Iio_subset_Iio (by omega)))
    set x := A.par y
    have hxy : x ≠ y := fun h => hy y hyT hyr h
    have hxT' : x ∈ A'.T := mem_erase.2 ⟨hxy, A.par_mem y hyT⟩
    have hσ' : IsOutMedian G σ (w - 2 + 2) := by rw [show w - 2 + 2 = w by omega]; exact hσ
    obtain ⟨p, _, _, hpP, hadj, hMp⟩ := hM.leaf_step hσ' (mem_image_of_mem f hxT')
    refine ⟨Function.update f y p, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [mem_coe] at ha hb
      by_cases hay : a = y <;> by_cases hby : b = y
      · rw [hay, hby]
      · subst hay
        rw [Function.update_self, Function.update_of_ne hby] at hab
        exact absurd (hab ▸ mem_image_of_mem f (mem_erase.2 ⟨hby, hb⟩)) hpP
      · subst hby
        rw [Function.update_self, Function.update_of_ne hay] at hab
        exact absurd (hab.symm ▸ mem_image_of_mem f (mem_erase.2 ⟨hay, ha⟩)) hpP
      · rw [Function.update_of_ne hay, Function.update_of_ne hby] at hab
        exact hfinj (mem_erase.2 ⟨hay, ha⟩) (mem_erase.2 ⟨hby, hb⟩) hab
    · intro z hz hzr
      by_cases hzy : z = y
      · subst hzy
        rw [Function.update_self, Function.update_of_ne hxy]
        refine ⟨fun _ => hadj, fun h => ?_⟩
        rw [hfy] at h; exact Bool.noConfusion h
      · have hpz : A.par z ≠ y := hy z hz hzr
        rw [Function.update_of_ne hzy, Function.update_of_ne hpz]
        exact hfarc z (mem_erase.2 ⟨hzy, hz⟩) hzr
    · have himg : A.T.image (Function.update f y p) = insert p (A'.T.image f) := by
        ext q
        simp only [mem_image, mem_insert]
        constructor
        · rintro ⟨z, hz, rfl⟩
          by_cases hzy : z = y
          · left; rw [hzy, Function.update_self]
          · right; exact ⟨z, mem_erase.2 ⟨hzy, hz⟩, (Function.update_of_ne hzy _ _).symm⟩
        · rintro (rfl | ⟨z, hz, rfl⟩)
          · exact ⟨y, hyT, Function.update_self _ _ _⟩
          · obtain ⟨hzy, hzT⟩ := mem_erase.1 hz
            exact ⟨z, hzT, Function.update_of_ne hzy _ _⟩
      rw [himg, show w = w - 2 + 2 by omega]
      exact hMp
  · have hnoleaf : ∀ u ∈ A.T, u ≠ A.r → fwd u = true → ∃ x ∈ A.T, x ≠ A.r ∧ A.par x = u := by
      intro u hu hur hfu
      by_contra h
      push Not at h
      exact hleaf ⟨u, hu, hur, hfu, h⟩
    by_cases htop : (A.tops fwd).Nonempty
    · ---------------------------------------------- the backward component with the deepest top
      obtain ⟨y, hyt, hmax⟩ := exists_max_image (A.tops fwd) A.rk htop
      obtain ⟨hyT, hyr, hfy, z0, hz0T, hz0r, hpz0, hfz0⟩ := mem_filter.1 hyt
      have hB := A.below_bwd fwd hnoleaf hyt hmax
      set B := A.below y with hBdef
      set m := #B with hm
      have hz0B : z0 ∈ B := mem_below_of_par hz0T (by rw [hpz0]; exact self_mem_below hyT)
      have hz0y : z0 ≠ y := by rintro rfl; rw [hfy] at hfz0; exact Bool.noConfusion hfz0
      have hm2 : 2 ≤ m := by
        have : ({y, z0} : Finset α) ⊆ B := by
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact self_mem_below hyT
          · rw [mem_singleton.1 hz]; exact hz0B
        have := card_le_card this
        rwa [card_pair (Ne.symm hz0y)] at this
      set A' := A.cut y hyr with hA'
      have hT' : A'.T = A.T.filter (· ∉ B) := rfl
      have hr' : A'.r = A.r := rfl
      have hp' : A'.par = A.par := rfl
      -- node count
      have hmB : m = #(A.below y) := rfl
      have hcardT : #A'.T + m = n := by
        have h1 : A.T.filter (· ∈ B) = B := by
          ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨A.below_subset y h, h⟩⟩
        have h3 := card_filter_add_card_filter_not (s := A.T) (· ∈ B)
        rw [h1] at h3
        rw [hT', ← hn]
        omega
      -- backward count: the component contributes `m − 1` backward arcs
      have hcardB : #(A'.bwd fwd) + (m - 1) = #(A.bwd fwd) := by
        have h1 : (A.bwd fwd).filter (· ∉ B) = A'.bwd fwd := by
          ext z
          simp only [bwd, hT', hr', mem_filter]
          tauto
        have h2 : (A.bwd fwd).filter (· ∈ B) = B.erase y := by
          ext z
          simp only [bwd, mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨_, _, hfz⟩, hzB⟩
            exact ⟨fun h => by rw [h, hfy] at hfz; exact Bool.noConfusion hfz, hzB⟩
          · rintro ⟨hzy, hzB⟩
            exact ⟨⟨A.below_subset y hzB, fun h => root_notMem_below hyr (h ▸ hzB), hB z hzB hzy⟩, hzB⟩
        have h3 := card_filter_add_card_filter_not (s := A.bwd fwd) (· ∈ B)
        rw [h2, h1, card_erase_of_mem (self_mem_below hyT)] at h3
        omega
      -- component count: exactly one top, `y`, is inside the subtree
      have hcardC : #(A'.tops fwd) + 1 = #(A.tops fwd) := by
        have h1 : (A.tops fwd).filter (· ∉ B) = A'.tops fwd := by
          ext z
          simp only [tops, hT', hr', hp', mem_filter]
          constructor
          · rintro ⟨⟨hz, hzr, hfz, u, hu, hur, hpu, hfu⟩, hzB⟩
            refine ⟨⟨hz, hzB⟩, hzr, hfz, u, ⟨hu, fun huB => ?_⟩, hur, hpu, hfu⟩
            have huy : u ≠ y := by rintro rfl; rw [hfy] at hfu; exact Bool.noConfusion hfu
            exact hzB (hpu ▸ par_mem_below huB huy)
          · rintro ⟨⟨hz, hzB⟩, hzr, hfz, u, ⟨hu, _⟩, hur, hpu, hfu⟩
            exact ⟨⟨hz, hzr, hfz, u, hu, hur, hpu, hfu⟩, hzB⟩
        have h2 : (A.tops fwd).filter (· ∈ B) = {y} := by
          ext z
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hzt, hzB⟩
            by_contra hzy
            have := hB z hzB hzy
            rw [(mem_filter.1 hzt).2.2.1] at this
            exact Bool.noConfusion this
          · rintro rfl; exact ⟨hyt, self_mem_below hyT⟩
        have h3 := card_filter_add_card_filter_not (s := A.tops fwd) (· ∈ B)
        rw [h2, h1, card_singleton] at h3
        omega
      have hcb' := A'.card_tops_le fwd
      -- embed the rest in the first `w − (4m − 4)` positions
      set w' := w - (4 * m - 4) with hw'
      have hww : w' + 2 * (2 * m - 2) = w := by omega
      obtain ⟨f, hfinj, hfarc, hM⟩ := ih #A'.T (by omega) A' fwd rfl
        (fun x hx hxr hpx => hsrc x (mem_filter.1 hx).1 hxr hpx) w' (by omega)
        (hσ.mono (by omega)) (hinj.mono (Set.Iio_subset_Iio (by omega)))
      set x0 := A.par y
      have hx0T' : x0 ∈ A'.T := mem_filter.2 ⟨A.par_mem y hyT, par_notMem_below hyT hyr⟩
      -- add `2m − 2` out-neighbours of `x0`'s position: Proposition 1, `2m − 2` times
      obtain ⟨S, hS, hSP, hSx, hPS⟩ :=
        hM.leaves_step (mem_image_of_mem f hx0T') (2 * m - 2) (by rw [hww]; exact hσ)
      rw [hww] at hPS
      -- embed the component (an in-branching rooted at `y`) inside those positions: Corollary 1
      let G' : Digraph ℕ := ⟨fun p q => G.Adj (σ p) (σ q)⟩
      let _ : DecidableRel G'.Adj := fun p q => inferInstanceAs (Decidable (G.Adj (σ p) (σ q)))
      have hSw : ∀ p ∈ S, p < w := fun p hp => hPS.1 p (mem_union_right _ hp)
      obtain ⟨g, hginj, hgS, hgarc⟩ := OutTree.exists_inEmbedding_of_finset (G := G')
        (A.subtree y hyT hyr) (show 2 ≤ #B from hm2) S (show 2 * #B - 2 ≤ #S by rw [hS])
        (fun p _ => hG.1 (σ p))
        (fun p hp q hq hpq => hG.2 (σ p) (σ q) (fun h => hpq (hinj (show p ∈ Set.Iio w from hSw p hp)
          (show q ∈ Set.Iio w from hSw q hq) h)))
      have hgS' : ∀ z ∈ B, g z ∈ S := hgS
      have hgarc' : ∀ z ∈ B, z ≠ y → G.Adj (σ (g z)) (σ (g (A.par z))) := by
        intro z hz hzy
        have := hgarc z hz hzy
        simp only [subtree, ite_eq_right hzy] at this
        exact this
      refine ⟨fun z => if z ∈ B then g z else f z, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [mem_coe] at ha hb
        by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;> simp only [haB, hbB, ite_true, ite_false] at hab
        · exact hginj haB hbB hab
        · exact absurd (mem_image_of_mem f (mem_filter.2 ⟨hb, hbB⟩))
            (disjoint_left.1 hSP (hab ▸ hgS' a haB))
        · exact absurd (mem_image_of_mem f (mem_filter.2 ⟨ha, haB⟩))
            (disjoint_left.1 hSP (hab.symm ▸ hgS' b hbB))
        · exact hfinj (mem_filter.2 ⟨ha, haB⟩) (mem_filter.2 ⟨hb, hbB⟩) hab
      · intro z hz hzr
        by_cases hzB : z ∈ B
        · by_cases hzy : z = y
          · have hx0B : A.par z ∉ B := hzy ▸ par_notMem_below hyT hyr
            simp only [hzB, hx0B, ite_true, ite_false]
            rw [hzy] at hzB ⊢
            refine ⟨fun _ => (hSx _ (hgS' _ hzB)).2, fun h => ?_⟩
            rw [hfy] at h; exact Bool.noConfusion h
          · have hfz := hB z hzB hzy
            have hpB : A.par z ∈ B := par_mem_below hzB hzy
            simp only [hzB, hpB, ite_true]
            refine ⟨fun h => ?_, fun _ => hgarc' z hzB hzy⟩
            rw [hfz] at h; exact Bool.noConfusion h
        · have hpB : A.par z ∉ B := fun h => hzB (mem_below_of_par hz h)
          simp only [hzB, hpB, ite_false]
          exact hfarc z (mem_filter.2 ⟨hz, hzB⟩) hzr
      · apply hPS.subset
        intro q hq
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
        by_cases hzB : z ∈ B
        · simp only [hzB, ite_true]; exact mem_union_right _ (hgS' z hzB)
        · simp only [hzB, ite_false]
          exact mem_union_left _ (mem_image_of_mem f (mem_filter.2 ⟨hz, hzB⟩))
    · ------------------------------------------------------------------ a single node
      have hall : ∀ x ∈ A.T, x = A.r := by
        by_contra hx
        push Not at hx
        obtain ⟨x, hxT, hxr⟩ := hx
        have h2 : 2 ≤ #A.T := by
          have : ({A.r, x} : Finset α) ⊆ A.T := by
            intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact A.root_mem
            · rw [mem_singleton.1 hz]; exact hxT
          have := card_le_card this
          rwa [card_pair (Ne.symm hxr)] at this
        obtain ⟨l, hlT, hlr, hl⟩ := A.exists_leaf h2
        have hfl : fwd l = false := by
          by_contra h
          exact hleaf ⟨l, hlT, hlr, by simpa using h, hl⟩
        exact htop (A.tops_nonempty fwd hsrc ⟨l, mem_filter.2 ⟨hlT, hlr, hfl⟩⟩)
      have hT : A.T = {A.r} := eq_singleton_iff_unique_mem.2 ⟨A.root_mem, hall⟩
      have hb0 : A.bwd fwd = ∅ := by
        rw [bwd, filter_eq_empty_iff]; intro x hx h; exact h.1 (hall x hx)
      have hc0 : A.tops fwd = ∅ := by
        rw [tops, filter_eq_empty_iff]; intro x hx h; exact h.1 (hall x hx)
      rw [hb0, hc0, card_empty] at hw
      rw [hT, card_singleton] at hn
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro a ha b hb _
        rw [hall a ha, hall b hb]
      · intro x hx hxr; exact absurd (hall x hx) hxr
      · rw [hT, image_singleton, show w = 2 by omega]
        exact isMSet_zero_two

/-- Theorem 1 in vertex terms: a finite tournament with at least `w = 2n + 2(b − c)` vertices contains every
well-rooted oriented tree on `n` nodes with `b` backward arcs and `c` backward components, arcs in their direction. -/
theorem exists_embedding_oriented [Fintype V] [DecidableEq V] (hG : G.IsTournament) (A : OutTree α)
    (fwd : α → Bool) (hsrc : ∀ x ∈ A.T, x ≠ A.r → A.par x = A.r → fwd x = true) (w : ℕ)
    (hw : w + 2 * #(A.tops fwd) = 2 * #A.T + 2 * #(A.bwd fwd)) (hV : w ≤ Fintype.card V) :
    ∃ g : α → V, Set.InjOn g A.T ∧
      ∀ x ∈ A.T, x ≠ A.r →
        (fwd x = true → G.Adj (g (A.par x)) (g x)) ∧ (fwd x = false → G.Adj (g x) (g (A.par x))) := by
  have hT1 : 1 ≤ #A.T := card_pos.2 ⟨A.r, A.root_mem⟩
  have hcb := A.card_tops_le fwd
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let _ : Inhabited V := Classical.inhabited_of_nonempty this
  obtain ⟨σ, hinj, _, hmed⟩ := exists_localMedian hG
  obtain ⟨f, hfinj, hfarc, hM⟩ := exists_mEmbedding_oriented (σ := σ) hG #A.T A fwd rfl hsrc w hw
    ((hmed.mono le_rfl hV).toOut) (hinj.mono (Set.Iio_subset_Iio hV))
  have hfw : ∀ x ∈ A.T, f x < w := fun x hx => hM.1 _ (mem_image_of_mem f hx)
  refine ⟨fun x => σ (f x), fun a ha b hb hab => hfinj ha hb ?_, hfarc⟩
  exact hinj (show f a ∈ Set.Iio (Fintype.card V) from lt_of_lt_of_le (hfw a ha) hV)
    (show f b ∈ Set.Iio (Fintype.card V) from lt_of_lt_of_le (hfw b hb) hV) hab

end OutTree

end SumnerFC

end
