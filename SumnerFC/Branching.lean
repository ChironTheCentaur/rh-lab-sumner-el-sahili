module

public import SumnerFC.MedianOrder

@[expose] public section

/-!
# El Sahili's Proposition 1 and Corollary 1: branchings in median orders

El Sahili, *Trees in tournaments*, JCTB 92 (2004) 183–187, Section 2.

Positions `0, …, m-1` of a position map `σ : ℕ → V` stand for the vertices `v₁, …, v_m` of a median order. A set
`P` of positions is an *M-set* of the window `[0, m)` (`IsMSet P m`) when every final section `[k, m)` with `k ≥ 1`
holds fewer than `|[k, m)|/2 + 1` points of `P`; an *M-embedding* is an embedding whose image is an M-set.

* `IsMSet.leaf_step` is Proposition 1: an M-set of `[0, m)` gains an out-neighbour of any of its points inside
  `[0, m + 2)` and stays an M-set there. `IsMSet.leaves_step` repeats it `k` times.
* `OutTree.exists_mEmbedding` is Corollary 1 for out-branchings: an out-branching on `n ≥ 2` nodes has an
  M-embedding in every window of length `≥ 2n − 2`.
* `OutTree.exists_inEmbedding_of_finset` is Corollary 1 for in-branchings, as Theorem 1 uses it: an in-branching on
  `n ≥ 2` nodes embeds into every set of `≥ 2n − 2` vertices on which the digraph is a tournament (through a median
  order of that set, read backwards).

Only the first half of property (M2) is used (`IsOutMedian`).
-/

open Finset

namespace SumnerFC

variable {V : Type*}

section Median

variable (G : Digraph V) [DecidableRel G.Adj]

/-- The first half of (M2) on the window `[0, m)`: `σ i` beats at least half of the positions `(i, j]`. -/
def IsOutMedian (σ : ℕ → V) (m : ℕ) : Prop :=
  ∀ i j, i < j → j < m → j - i ≤ 2 * #((Ioc i j).filter (fun k => G.Adj (σ i) (σ k)))

variable {G}

lemma IsLocalMedian.toOut {σ : ℕ → V} {m : ℕ} (h : IsLocalMedian G σ 0 m) : IsOutMedian G σ m :=
  fun i j hij hj => (h i j (Nat.zero_le _) hij hj).1

lemma IsOutMedian.mono {σ : ℕ → V} {m m' : ℕ} (h : IsOutMedian G σ m) (hm : m' ≤ m) :
    IsOutMedian G σ m' :=
  fun i j hij hj => h i j hij (lt_of_lt_of_le hj hm)

end Median

/-! ### M-sets and Proposition 1 -/

/-- `P` is an M-set of the window `[0, m)`: its points lie in the window and every final section `[k, m)`,
`k ≥ 1`, holds fewer than half its length plus one of them. -/
def IsMSet (P : Finset ℕ) (m : ℕ) : Prop :=
  (∀ p ∈ P, p < m) ∧ ∀ k, 1 ≤ k → 2 * #(P.filter (fun q => k ≤ q)) < m - k + 2

lemma IsMSet.mono {P : Finset ℕ} {m m' : ℕ} (h : IsMSet P m) (hm : m ≤ m') : IsMSet P m' := by
  refine ⟨fun p hp => lt_of_lt_of_le (h.1 p hp) hm, fun k hk => ?_⟩
  have := h.2 k hk
  omega

lemma IsMSet.subset {P Q : Finset ℕ} {m : ℕ} (h : IsMSet P m) (hQ : Q ⊆ P) : IsMSet Q m := by
  refine ⟨fun p hp => h.1 p (hQ hp), fun k hk => ?_⟩
  have h1 := h.2 k hk
  have h2 : #(Q.filter (fun q => k ≤ q)) ≤ #(P.filter (fun q => k ≤ q)) :=
    card_le_card (filter_subset_filter _ hQ)
  omega

variable {G : Digraph V} [DecidableRel G.Adj] {σ : ℕ → V}

/-- **Proposition 1** (El Sahili). An M-set `P` of `[0, m)` and a point `i ∈ P`: the window `[0, m + 2)` has a
position `p > i` outside `P` with `σ i → σ p`, and `P ∪ {p}` is an M-set of `[0, m + 2)`. -/
theorem IsMSet.leaf_step {P : Finset ℕ} {m i : ℕ} (hσ : IsOutMedian G σ (m + 2)) (hP : IsMSet P m)
    (hi : i ∈ P) :
    ∃ p, i < p ∧ p < m + 2 ∧ p ∉ P ∧ G.Adj (σ i) (σ p) ∧ IsMSet (insert p P) (m + 2) := by
  have him : i < m := hP.1 i hi
  have hmed := hσ i (m + 1) (by omega) (by omega)
  have hPQ := hP.2 (i + 1) (by omega)
  have hlt : #(P.filter (fun q => i + 1 ≤ q)) <
      #((Ioc i (m + 1)).filter (fun k => G.Adj (σ i) (σ k))) := by omega
  obtain ⟨p, hpO, hpQ⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hpI, hadj⟩ := mem_filter.1 hpO
  obtain ⟨hip, hpm⟩ := mem_Ioc.1 hpI
  have hpP : p ∉ P := fun h => hpQ (mem_filter.2 ⟨h, by omega⟩)
  refine ⟨p, hip, by omega, hpP, hadj, ?_, fun k hk => ?_⟩
  · intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · omega
    · exact lt_of_lt_of_le (hP.1 q hq) (by omega)
  · have h1 := hP.2 k hk
    have h2 : #((insert p P).filter (fun q => k ≤ q)) ≤ #(P.filter (fun q => k ≤ q)) + 1 := by
      rw [filter_insert]
      split_ifs
      · exact card_insert_le _ _
      · omega
    have h3 : p < k → #((insert p P).filter (fun q => k ≤ q)) = #(P.filter (fun q => k ≤ q)) := by
      intro hpk
      rw [filter_insert, ite_eq_right (by omega)]
    have h4 : m < k → #(P.filter (fun q => k ≤ q)) = 0 := by
      intro hmk
      rw [card_eq_zero, filter_eq_empty_iff]
      intro q hq
      have := hP.1 q hq
      omega
    by_cases hkm : k ≤ m
    · omega
    · by_cases hpk : p < k
      · have := h3 hpk; have := h4 (by omega); omega
      · have := h4 (by omega); omega

/-- Proposition 1 applied `k` times at the same point: `k` fresh out-neighbours of `σ i` in `[0, m + 2k)`. -/
theorem IsMSet.leaves_step {P : Finset ℕ} {m i : ℕ} (hP : IsMSet P m) (hi : i ∈ P) :
    ∀ k, IsOutMedian G σ (m + 2 * k) →
      ∃ S : Finset ℕ, #S = k ∧ Disjoint S P ∧ (∀ p ∈ S, i < p ∧ G.Adj (σ i) (σ p)) ∧
        IsMSet (P ∪ S) (m + 2 * k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, rfl, disjoint_empty_left _, by simp, by simpa using hP⟩
  | succ k ih =>
    intro hσ
    obtain ⟨S, hS, hSP, hSi, hPS⟩ := ih (hσ.mono (by omega))
    have hσ' : IsOutMedian G σ (m + 2 * k + 2) := by
      have : m + 2 * k + 2 = m + 2 * (k + 1) := by omega
      rw [this]; exact hσ
    obtain ⟨p, hip, _, hpPS, hadj, hM⟩ := hPS.leaf_step hσ' (mem_union_left _ hi)
    refine ⟨insert p S, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => hpPS (mem_union_right _ h)), hS]
    · exact disjoint_insert_left.2 ⟨fun h => hpPS (mem_union_left _ h), hSP⟩
    · intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact ⟨hip, hadj⟩
      · exact hSi q hq
    · have : P ∪ insert p S = insert p (P ∪ S) := by
        ext; simp only [mem_union, mem_insert]; tauto
      rw [this, show m + 2 * (k + 1) = m + 2 * k + 2 by omega]
      exact hM

/-! ### Rooted trees given by parent pointers -/

/-- A finite rooted tree on node set `T`, given by parent pointers and a rank that grows away from the root
(which rules out cycles). As an out-branching its arcs are `par x → x`; as an in-branching, `x → par x`. -/
structure OutTree (α : Type*) where
  T : Finset α
  r : α
  par : α → α
  rk : α → ℕ
  root_mem : r ∈ T
  par_root : par r = r
  par_mem : ∀ x ∈ T, par x ∈ T
  rk_lt : ∀ x ∈ T, x ≠ r → rk (par x) < rk x

namespace OutTree

variable {α : Type*} [DecidableEq α]

/-- A tree with at least two nodes has a non-root node with no children (one of maximal rank). -/
lemma exists_leaf (A : OutTree α) (h : 2 ≤ #A.T) :
    ∃ y ∈ A.T, y ≠ A.r ∧ ∀ x ∈ A.T, x ≠ A.r → A.par x ≠ y := by
  have hne : (A.T.erase A.r).Nonempty := by
    rw [← card_pos, card_erase_of_mem A.root_mem]; omega
  obtain ⟨y, hy, hmax⟩ := exists_max_image (A.T.erase A.r) A.rk hne
  obtain ⟨hyr, hyT⟩ := mem_erase.1 hy
  refine ⟨y, hyT, hyr, fun x hx hxr hxy => ?_⟩
  have h1 := A.rk_lt x hx hxr
  have h2 := hmax x (mem_erase.2 ⟨hxr, hx⟩)
  rw [hxy] at h1
  omega

/-- The tree with a childless non-root node `y` removed. -/
def eraseLeaf (A : OutTree α) (y : α) (hyr : y ≠ A.r) (hy : ∀ x ∈ A.T, x ≠ A.r → A.par x ≠ y) :
    OutTree α where
  T := A.T.erase y
  r := A.r
  par := A.par
  rk := A.rk
  root_mem := mem_erase.2 ⟨Ne.symm hyr, A.root_mem⟩
  par_root := A.par_root
  par_mem := by
    intro x hx
    obtain ⟨hxy, hxT⟩ := mem_erase.1 hx
    refine mem_erase.2 ⟨?_, A.par_mem x hxT⟩
    by_cases hxr : x = A.r
    · rw [hxr, A.par_root]; exact Ne.symm hyr
    · exact hy x hxT hxr
  rk_lt := fun x hx hxr => A.rk_lt x (mem_of_mem_erase hx) hxr

/-- **Corollary 1** (El Sahili) for out-branchings: an out-branching on `n ≥ 2` nodes has an M-embedding in every
window of length `2n − 2` of a position map satisfying the first half of (M2). -/
theorem exists_mEmbedding :
    ∀ (n : ℕ) (A : OutTree α), #A.T = n → 2 ≤ n → IsOutMedian G σ (2 * n - 2) →
      ∃ f : α → ℕ, Set.InjOn f A.T ∧ (∀ x ∈ A.T, x ≠ A.r → G.Adj (σ (f (A.par x))) (σ (f x))) ∧
        IsMSet (A.T.image f) (2 * n - 2) := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro A hcard hn hσ
    obtain ⟨y, hyT, hyr, hleaf⟩ := A.exists_leaf (by omega)
    by_cases h2 : n = 1
    · -- two nodes: the root at position 0, the other node at position 1
      subst h2
      have hT : A.T = {A.r, y} := by
        symm
        apply eq_of_subset_of_card_le
        · intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact A.root_mem
          · rw [mem_singleton.1 hz]; exact hyT
        · rw [hcard, card_pair (Ne.symm hyr)]
      have hpy : A.par y = A.r := by
        have := A.par_mem y hyT
        rw [hT] at this
        rcases mem_insert.1 this with h | h
        · exact h
        · exact absurd (mem_singleton.1 h) (hleaf y hyT hyr)
      refine ⟨fun z => if z = A.r then 0 else 1, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [mem_coe, hT, mem_insert, mem_singleton] at ha hb
        simp only at hab
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      · intro z hz hzr
        rw [hT] at hz
        rcases mem_insert.1 hz with h | h
        · exact absurd h hzr
        · rw [mem_singleton.1 h] at hzr ⊢
          simp only [hpy, ite_eq_right hzr]
          have := (hσ 0 1 (by omega) (by omega))
          by_contra hadj
          have h0 : (Ioc 0 1).filter (fun k => G.Adj (σ 0) (σ k)) = ∅ := by
            rw [filter_eq_empty_iff]
            intro k hk
            rw [show k = 1 by simpa using hk]
            exact hadj
          rw [h0] at this
          simp at this
      · refine ⟨?_, fun k hk => ?_⟩
        · intro p hp
          rw [hT, image_insert, image_singleton, ite_eq_left rfl, ite_eq_right hyr] at hp
          simp only [mem_insert, mem_singleton] at hp
          omega
        · rw [hT, image_insert, image_singleton, ite_eq_left rfl, ite_eq_right hyr]
          rcases Nat.lt_or_ge k 2 with hk2 | hk2
          · obtain rfl : k = 1 := by omega
            decide
          · have h0 : ({0, 1} : Finset ℕ).filter (fun q => k ≤ q) = ∅ := by
              rw [filter_eq_empty_iff]
              intro q hq
              simp only [mem_insert, mem_singleton] at hq
              omega
            rw [h0, card_empty]
            omega
    · -- remove the leaf `y`, embed the rest, put `y` back with Proposition 1
      set A' := A.eraseLeaf y hyr hleaf
      have hcard' : #A'.T = n := by
        show #(A.T.erase y) = n
        rw [card_erase_of_mem hyT, hcard]; rfl
      have hσ' : IsOutMedian G σ (2 * n - 2) := hσ.mono (by omega)
      obtain ⟨f, hinj, harc, hM⟩ := ih A' hcard' (by omega) hσ'
      set x := A.par y
      have hxy : x ≠ y := fun h => hleaf y hyT hyr h
      have hxT' : x ∈ A'.T := mem_erase.2 ⟨hxy, A.par_mem y hyT⟩
      have hσ'' : IsOutMedian G σ (2 * n - 2 + 2) := by
        rw [show 2 * n - 2 + 2 = 2 * (n + 1) - 2 by omega]; exact hσ
      obtain ⟨p, _, _, hpP, hadj, hMp⟩ := hM.leaf_step hσ'' (mem_image_of_mem f hxT')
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
          exact hinj (mem_erase.2 ⟨hay, ha⟩) (mem_erase.2 ⟨hby, hb⟩) hab
      · intro z hz hzr
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self, Function.update_of_ne hxy]
          exact hadj
        · have hpz : A.par z ≠ y := hleaf z hz hzr
          rw [Function.update_of_ne hzy, Function.update_of_ne hpz]
          exact harc z (mem_erase.2 ⟨hzy, hz⟩) hzr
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
        rw [himg, show 2 * (n + 1) - 2 = 2 * n - 2 + 2 by omega]
        exact hMp

end OutTree

/-! ### In-branchings, through a median order read backwards -/

/-- The converse digraph. -/
def rev (G : Digraph V) : Digraph V := ⟨fun u v => G.Adj v u⟩

instance (G : Digraph V) [DecidableRel G.Adj] : DecidableRel (rev G).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj v u))

/-- Reading a local median order backwards gives the first half of (M2) for the converse digraph (it is the second
half of (M2) for the original one). -/
lemma IsLocalMedian.rev_out {m : ℕ} (h : IsLocalMedian G σ 0 m) :
    IsOutMedian (rev G) (fun k => σ (m - 1 - k)) m := by
  intro i j hij hj
  have h2 := (h (m - 1 - j) (m - 1 - i) (Nat.zero_le _) (by omega) (by omega)).2
  have hcard : #((Ioc i j).filter (fun k => (rev G).Adj (σ (m - 1 - i)) (σ (m - 1 - k)))) =
      #((Ico (m - 1 - j) (m - 1 - i)).filter (fun k => G.Adj (σ k) (σ (m - 1 - i)))) := by
    apply card_nbij' (fun k => m - 1 - k) (fun k => m - 1 - k)
    · intro k hk
      simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at hk
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
      exact ⟨by omega, hk.2⟩
    · intro k hk
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hk
      simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      show G.Adj (σ (m - 1 - (m - 1 - k))) (σ (m - 1 - i))
      rw [show m - 1 - (m - 1 - k) = k by omega]; exact hk.2
    · intro k hk
      simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at hk
      show m - 1 - (m - 1 - k) = k
      omega
    · intro k hk
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hk
      show m - 1 - (m - 1 - k) = k
      omega
  rw [hcard]
  have : m - 1 - i - (m - 1 - j) = j - i := by omega
  omega

/-- A finite set of vertices on which `G` is a tournament has a local median order. -/
theorem exists_localMedian_finset [DecidableEq V] (S : Finset V) (hS : S.Nonempty)
    (hirr : ∀ v ∈ S, ¬ G.Adj v v) (htour : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)) :
    ∃ τ : ℕ → V, Set.InjOn τ (Set.Iio #S) ∧ (∀ k < #S, τ k ∈ S) ∧ IsLocalMedian G τ 0 #S := by
  let H : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
  let _ : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  let _ : Inhabited S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hH : H.IsTournament := by
    refine ⟨fun a => hirr a.1 a.2, fun a b hab => htour a.1 a.2 b.1 b.2 ?_⟩
    exact fun h => hab (Subtype.ext h)
  obtain ⟨ρ, hinj, _, hmed⟩ := exists_localMedian hH
  rw [Fintype.card_coe] at hinj hmed
  refine ⟨fun k => (ρ k).1, fun a ha b hb hab => hinj ha hb (Subtype.ext hab), fun k _ => (ρ k).2, ?_⟩
  intro i j hi hij hj
  convert hmed i j hi hij hj using 0

/-- **Corollary 1** (El Sahili) for in-branchings, in the form Theorem 1 uses: an in-branching (arcs `x → par x`)
on `n ≥ 2` nodes embeds into every set `S` of at least `2n − 2` vertices on which `G` is a tournament. -/
theorem OutTree.exists_inEmbedding_of_finset [DecidableEq V] {α : Type*} [DecidableEq α] (A : OutTree α)
    (hn : 2 ≤ #A.T) (S : Finset V) (hS : 2 * #A.T - 2 ≤ #S)
    (hirr : ∀ v ∈ S, ¬ G.Adj v v) (htour : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)) :
    ∃ g : α → V, Set.InjOn g A.T ∧ (∀ x ∈ A.T, g x ∈ S) ∧
      ∀ x ∈ A.T, x ≠ A.r → G.Adj (g x) (g (A.par x)) := by
  have hSne : S.Nonempty := by rw [← card_pos]; omega
  obtain ⟨τ, hτinj, hτS, hτ⟩ := exists_localMedian_finset S hSne hirr htour
  set m := #S
  have hrev := hτ.rev_out
  obtain ⟨f, hfinj, hfarc, hfM⟩ :=
    OutTree.exists_mEmbedding (G := rev G) (σ := fun k => τ (m - 1 - k)) #A.T A rfl hn (hrev.mono hS)
  have hfm : ∀ x ∈ A.T, f x < m := fun x hx => by
    have := hfM.1 (f x) (mem_image_of_mem f hx); omega
  refine ⟨fun x => τ (m - 1 - f x), ?_, fun x hx => hτS _ (by have := hfm x hx; omega), ?_⟩
  · intro a ha b hb hab
    have ha' := hfm a ha
    have hb' := hfm b hb
    have := hτinj (show m - 1 - f a ∈ Set.Iio m by simp; omega)
      (show m - 1 - f b ∈ Set.Iio m by simp; omega) hab
    exact hfinj ha hb (by omega)
  · intro x hx hxr
    exact hfarc x hx hxr

end SumnerFC

end
