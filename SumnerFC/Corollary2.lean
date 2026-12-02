module

public import SumnerFC.Oriented

@[expose] public section

/-!
# El Sahili's Corollary 2: the `3n − 3` bound, by choice of root and of converse

El Sahili, *Trees in tournaments*, JCTB 92 (2004) 183–187, Corollary 2.

The oriented tree is an `OutTree` (any root) together with an arc relation `adj` that orients each tree edge
`{x, par x}` in exactly one direction (`hor`). `Realizes A adj G g` says `g` is injective on the nodes and maps every
tree arc onto an arc of `G` in its own direction.

The paper chooses the root to minimise `d = b − c`, says the root is then a source, and then takes the converse
"if needed" to get `b ≤ (n − 1)/2`, without checking that the converse is still well-rooted at that root (gap 2 of
`PLAN.md`). This file minimises **`b`** instead, over roots and over `adj`/converse, which needs no bookkeeping of `c`:
re-rooting at a backward child `u` of the root lowers `b` by exactly one, so a root of least `b` is a source, and
`b + b′ = n − 1` gives `2b ≤ n − 1` at it.

* `reroot`: re-root an `OutTree` at a child `u` of its root. The node set and the set of tree edges are unchanged
  (`Realizes.of_reroot`), and the backward set loses exactly `u` (`bwd_reroot`).
* `card_bwd_add_card_bwd_flip`: at any root, `b(adj) + b(converse) = n − 1`, so one of the two has `2b ≤ n − 1`.
* `exists_realizes_of_le`: by induction on `b`, re-root at backward children (each step keeps `2b ≤ n − 1`) until
  the root is a source. Then `b = 0` is an out-branching (Corollary 1, window `2n − 2`, which is what `n = 2` needs);
  otherwise a backward component exists (`tops_nonempty`), so `c ≥ 1` and Theorem 1's window
  `2n + 2b − 2c ≤ 2n + (n − 1) − 2 = 3n − 3`.
* `exists_realizes`: Corollary 2. Every oriented tree on `n ≥ 2` nodes embeds, arcs in their direction, in every
  tournament with at least `3n − 3` vertices (the converse case runs in `rev G`).
-/

open Finset

namespace SumnerFC

namespace OutTree

variable {α : Type*} [DecidableEq α]

/-! ### Re-rooting at a child of the root -/

/-- Re-root `A` at a child `u` of its root: `par r = u`, `par u = u`, every other parent unchanged. The new rank is
`rk − rk u` below `u` and `rk + 1` elsewhere. -/
noncomputable def reroot (A : OutTree α) (u : α) (hu : u ∈ A.T) (hur : u ≠ A.r) : OutTree α where
  T := A.T
  r := u
  par := fun x => if x = A.r then u else if x = u then u else A.par x
  rk := fun x => if x ∈ A.below u then A.rk x - A.rk u else A.rk x + 1
  root_mem := hu
  par_root := by simp [hur]
  par_mem := by
    intro x hx
    by_cases hxr : x = A.r
    · simp [hxr, hu]
    by_cases hxu : x = u
    · simp [hxu, hu]
    · simp only [hxr, hxu, ite_false]; exact A.par_mem x hx
  rk_lt := by
    intro x hx hxu
    by_cases hxr : x = A.r
    · subst hxr
      simp only [ite_true, self_mem_below hu, root_notMem_below hur, ite_false, Nat.sub_self]
      omega
    simp only [hxr, hxu, ite_false]
    have hlt := A.rk_lt x hx hxr
    by_cases hxB : x ∈ A.below u
    · have hpB := par_mem_below hxB hxu
      have hle : A.rk u ≤ A.rk (A.par x) := by
        by_cases hpu : A.par x = u
        · rw [hpu]
        · exact (rk_lt_of_mem_below hur hpB hpu).le
      simp only [hpB, hxB, ite_true]
      omega
    · have hpB : A.par x ∉ A.below u := fun h => hxB (mem_below_of_par hx h)
      simp only [hpB, hxB, ite_false]
      omega

@[simp] lemma reroot_T (A : OutTree α) (u : α) (hu : u ∈ A.T) (hur : u ≠ A.r) : (A.reroot u hu hur).T = A.T := rfl
@[simp] lemma reroot_r (A : OutTree α) (u : α) (hu : u ∈ A.T) (hur : u ≠ A.r) : (A.reroot u hu hur).r = u := rfl

lemma reroot_par_root (A : OutTree α) (u : α) (hu : u ∈ A.T) (hur : u ≠ A.r) :
    (A.reroot u hu hur).par A.r = u := by
  show (if A.r = A.r then u else _) = u
  exact ite_eq_left rfl

lemma reroot_par_of_ne (A : OutTree α) (u : α) (hu : u ∈ A.T) (hur : u ≠ A.r) {x : α} (hxr : x ≠ A.r)
    (hxu : x ≠ u) : (A.reroot u hu hur).par x = A.par x := by
  show (if x = A.r then u else if x = u then u else A.par x) = A.par x
  rw [ite_eq_right hxr, ite_eq_right hxu]

/-! ### Orientations and realisations -/

instance instDecidableRelFlip (adj : α → α → Prop) [DecidableRel adj] : DecidableRel (flip adj) :=
  fun a b => inferInstanceAs (Decidable (adj b a))

/-- `adj` orients every tree edge `{x, par x}` in exactly one direction. -/
def IsOrient (A : OutTree α) (adj : α → α → Prop) : Prop :=
  ∀ x ∈ A.T, x ≠ A.r → (adj (A.par x) x ↔ ¬ adj x (A.par x))

/-- The forward flag of `adj`: `true` on a node whose tree edge points away from the root. -/
def fwdOf (A : OutTree α) (adj : α → α → Prop) [DecidableRel adj] : α → Bool :=
  fun x => decide (adj (A.par x) x)

/-- `g` is injective on the nodes and maps every tree arc onto an arc of `G` in its own direction. -/
def Realizes {V : Type*} (A : OutTree α) (adj : α → α → Prop) (G : Digraph V) (g : α → V) : Prop :=
  Set.InjOn g A.T ∧ ∀ x ∈ A.T, x ≠ A.r →
    (adj (A.par x) x → G.Adj (g (A.par x)) (g x)) ∧ (adj x (A.par x) → G.Adj (g x) (g (A.par x)))

lemma IsOrient.reroot {A : OutTree α} {adj : α → α → Prop} (h : A.IsOrient adj) {u : α} (hu : u ∈ A.T)
    (hur : u ≠ A.r) (hpu : A.par u = A.r) : (A.reroot u hu hur).IsOrient adj := by
  intro x hx hxu
  simp only [reroot_r] at hxu
  by_cases hxr : x = A.r
  · subst hxr
    rw [reroot_par_root]
    have := h u hu hur
    rw [hpu] at this
    tauto
  · rw [reroot_par_of_ne A u hu hur hxr hxu]
    exact h x hx hxr

/-- The tree edges of `A` and of its re-rooting coincide, so a realisation of one is a realisation of the other. -/
lemma Realizes.of_reroot {V : Type*} {G : Digraph V} {A : OutTree α} {adj : α → α → Prop} {u : α} (hu : u ∈ A.T)
    (hur : u ≠ A.r) (hpu : A.par u = A.r) {g : α → V} (h : (A.reroot u hu hur).Realizes adj G g) :
    A.Realizes adj G g := by
  refine ⟨h.1, fun x hx hxr => ?_⟩
  by_cases hxu : x = u
  · subst hxu
    have := h.2 A.r A.root_mem (Ne.symm hur)
    rw [reroot_par_root] at this
    rw [hpu]
    exact ⟨this.2, this.1⟩
  · have := h.2 x hx hxu
    rwa [reroot_par_of_ne A u hu hur hxr hxu] at this

lemma mem_bwd_fwdOf {A : OutTree α} {adj : α → α → Prop} [DecidableRel adj] (h : A.IsOrient adj) {x : α} :
    x ∈ A.bwd (A.fwdOf adj) ↔ x ∈ A.T ∧ x ≠ A.r ∧ adj x (A.par x) := by
  unfold bwd fwdOf
  rw [mem_filter]
  constructor
  · rintro ⟨hx, hxr, hf⟩
    refine ⟨hx, hxr, ?_⟩
    have := h x hx hxr
    simp only [decide_eq_false_iff_not] at hf
    tauto
  · rintro ⟨hx, hxr, ha⟩
    refine ⟨hx, hxr, ?_⟩
    have := h x hx hxr
    simp only [decide_eq_false_iff_not]
    tauto

/-- Re-rooting at a backward child `u` of the root removes exactly `u` from the backward set. -/
lemma bwd_reroot {A : OutTree α} {adj : α → α → Prop} [DecidableRel adj] (h : A.IsOrient adj) {u : α}
    (hu : u ∈ A.T) (hur : u ≠ A.r) (hpu : A.par u = A.r) (hbu : adj u A.r) :
    (A.reroot u hu hur).bwd ((A.reroot u hu hur).fwdOf adj) = (A.bwd (A.fwdOf adj)).erase u := by
  ext x
  rw [mem_bwd_fwdOf (h.reroot hu hur hpu), mem_erase, mem_bwd_fwdOf h, reroot_T, reroot_r]
  constructor
  · rintro ⟨hx, hxu, ha⟩
    have hxr : x ≠ A.r := by
      rintro rfl
      rw [reroot_par_root] at ha
      have := h u hu hur
      rw [hpu] at this
      tauto
    rw [reroot_par_of_ne A u hu hur hxr hxu] at ha
    exact ⟨hxu, hx, hxr, ha⟩
  · rintro ⟨hxu, hx, hxr, ha⟩
    refine ⟨hx, hxu, ?_⟩
    rwa [reroot_par_of_ne A u hu hur hxr hxu]

/-- `b(adj) + b(converse) = n − 1` at any root. -/
lemma card_bwd_add_card_bwd_flip {A : OutTree α} {adj : α → α → Prop} [DecidableRel adj] (h : A.IsOrient adj) :
    #(A.bwd (A.fwdOf adj)) + #(A.bwd (A.fwdOf (flip adj))) + 1 = #A.T := by
  have hflip : A.IsOrient (flip adj) := fun x hx hxr => by
    have := h x hx hxr
    simp only [flip]
    tauto
  have h1 : A.bwd (A.fwdOf adj) = (A.T.erase A.r).filter (fun x => adj x (A.par x)) := by
    ext x; rw [mem_bwd_fwdOf h, mem_filter, mem_erase]; tauto
  have h2 : A.bwd (A.fwdOf (flip adj)) = (A.T.erase A.r).filter (fun x => ¬ adj x (A.par x)) := by
    ext x
    rw [mem_bwd_fwdOf hflip, mem_filter, mem_erase]
    simp only [flip]
    constructor
    · rintro ⟨hx, hxr, ha⟩; have := h x hx hxr; exact ⟨⟨hxr, hx⟩, by tauto⟩
    · rintro ⟨⟨hxr, hx⟩, ha⟩; have := h x hx hxr; exact ⟨hx, hxr, by tauto⟩
  rw [h1, h2, card_filter_add_card_filter_not, card_erase_of_mem A.root_mem]
  have : 1 ≤ #A.T := card_pos.2 ⟨A.r, A.root_mem⟩
  omega

/-! ### Corollary 2 -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- The well-rooted case: root a source and `2b ≤ n − 1`. -/
theorem exists_realizes_wellRooted (hG : G.IsTournament) (A : OutTree α) (adj : α → α → Prop) [DecidableRel adj]
    (h : A.IsOrient adj) (hn : 2 ≤ #A.T) (hb : 2 * #(A.bwd (A.fwdOf adj)) + 1 ≤ #A.T)
    (hsrc : ∀ x ∈ A.T, x ≠ A.r → A.par x = A.r → A.fwdOf adj x = true)
    (hV : 3 * #A.T - 3 ≤ Fintype.card V) : ∃ g : α → V, A.Realizes adj G g := by
  -- a node is backward iff its arc points to its parent
  have hback : ∀ x ∈ A.T, x ≠ A.r → (A.fwdOf adj x = false ↔ adj x (A.par x)) := by
    intro x hx hxr
    have := mem_bwd_fwdOf (A := A) h (x := x)
    unfold bwd at this
    rw [mem_filter] at this
    constructor
    · intro hf; exact (this.1 ⟨hx, hxr, hf⟩).2.2
    · intro ha; exact (this.2 ⟨hx, hxr, ha⟩).2.2
  rcases (A.bwd (A.fwdOf adj)).eq_empty_or_nonempty with hemp | hne
  · -- out-branching: Corollary 1 (window `2n − 2`), via in-branchings of `rev G`
    obtain ⟨g, hginj, -, hgarc⟩ := A.exists_inEmbedding_of_finset (G := rev G) hn univ
      (by rw [card_univ]; omega) (fun v _ => hG.1 v)
      (fun a _ b _ hab => by
        show G.Adj b a ↔ ¬ G.Adj a b
        exact hG.2 b a (Ne.symm hab))
    refine ⟨g, hginj, fun x hx hxr => ⟨fun _ => hgarc x hx hxr, fun ha => ?_⟩⟩
    have : x ∈ A.bwd (A.fwdOf adj) := (mem_bwd_fwdOf h).2 ⟨hx, hxr, ha⟩
    rw [hemp] at this
    exact absurd this (notMem_empty x)
  · -- Theorem 1 with `c ≥ 1`
    have hc := card_pos.2 (A.tops_nonempty (A.fwdOf adj) hsrc hne)
    have hcb := A.card_tops_le (A.fwdOf adj)
    obtain ⟨g, hginj, hgarc⟩ := A.exists_embedding_oriented hG (A.fwdOf adj) hsrc
      (2 * #A.T + 2 * #(A.bwd (A.fwdOf adj)) - 2 * #(A.tops (A.fwdOf adj))) (by omega) (by omega)
    refine ⟨g, hginj, fun x hx hxr => ⟨fun ha => (hgarc x hx hxr).1 ?_, fun ha => (hgarc x hx hxr).2 ?_⟩⟩
    · simp only [fwdOf, decide_eq_true_eq]; exact ha
    · exact (hback x hx hxr).2 ha

/-- Induction on `b`: re-root at backward children of the root until it is a source; `2b ≤ n − 1` is kept. -/
theorem exists_realizes_of_le (hG : G.IsTournament) (adj : α → α → Prop) [DecidableRel adj] :
    ∀ (k : ℕ) (A : OutTree α), #(A.bwd (A.fwdOf adj)) = k → A.IsOrient adj → 2 ≤ #A.T →
      2 * k + 1 ≤ #A.T → 3 * #A.T - 3 ≤ Fintype.card V → ∃ g : α → V, A.Realizes adj G g := by
  intro k
  induction k with
  | zero =>
    intro A hk h hn hb hV
    refine A.exists_realizes_wellRooted hG adj h hn (by omega) (fun x hx hxr _ => ?_) hV
    by_contra hf
    have : x ∈ A.bwd (A.fwdOf adj) := mem_filter.2 ⟨hx, hxr, by simpa using hf⟩
    rw [card_eq_zero.1 hk] at this
    exact notMem_empty x this
  | succ k ih =>
    intro A hk h hn hb hV
    by_cases hsrc : ∀ x ∈ A.T, x ≠ A.r → A.par x = A.r → A.fwdOf adj x = true
    · exact A.exists_realizes_wellRooted hG adj h hn (by omega) hsrc hV
    push Not at hsrc
    obtain ⟨u, hu, hur, hpu, hfu⟩ := hsrc
    have hbu : u ∈ A.bwd (A.fwdOf adj) := mem_filter.2 ⟨hu, hur, by simpa using hfu⟩
    have hadj : adj u A.r := by
      have := ((mem_bwd_fwdOf h).1 hbu).2.2
      rwa [hpu] at this
    have hk' : #((A.reroot u hu hur).bwd ((A.reroot u hu hur).fwdOf adj)) = k := by
      rw [bwd_reroot h hu hur hpu hadj, card_erase_of_mem hbu, hk, Nat.add_sub_cancel]
    obtain ⟨g, hg⟩ := ih (A.reroot u hu hur) hk' (h.reroot hu hur hpu) hn (by simp only [reroot_T]; omega) hV
    exact ⟨g, Realizes.of_reroot hu hur hpu hg⟩

/-- **Corollary 2** (El Sahili). Every oriented tree on `n ≥ 2` nodes, rooted anywhere, embeds with every arc in its
direction into every tournament with at least `3n − 3` vertices. -/
theorem exists_realizes (hG : G.IsTournament) (A : OutTree α) (adj : α → α → Prop) [DecidableRel adj]
    (h : A.IsOrient adj) (hn : 2 ≤ #A.T) (hV : 3 * #A.T - 3 ≤ Fintype.card V) :
    ∃ g : α → V, A.Realizes adj G g := by
  have hsum := card_bwd_add_card_bwd_flip h
  by_cases hb : 2 * #(A.bwd (A.fwdOf adj)) + 1 ≤ #A.T
  · exact exists_realizes_of_le hG adj _ A rfl h hn hb hV
  · -- the converse has `2b ≤ n − 1`: embed it in `rev G`
    have hflip : A.IsOrient (flip adj) := fun x hx hxr => by
      have := h x hx hxr
      simp only [flip]
      tauto
    have hGr : (rev G).IsTournament :=
      ⟨fun v => hG.1 v, fun a b hab => by
        show G.Adj b a ↔ ¬ G.Adj a b
        exact hG.2 b a (Ne.symm hab)⟩
    obtain ⟨g, hginj, hg⟩ :=
      exists_realizes_of_le (G := rev G) hGr (flip adj) _ A rfl hflip hn (by omega) hV
    exact ⟨g, hginj, fun x hx hxr => ⟨(hg x hx hxr).2, (hg x hx hxr).1⟩⟩

end OutTree

end SumnerFC

end
