module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Tournament, orientation and digraph homomorphism, copied from formal-conjectures

Verbatim from google-deepmind/formal-conjectures `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`
(commit pinned in `controls/sumner_fc_fidelity.py`): `IsTournament`, `IsOrientation`, `Hom` and its notation and
coercion. `homCount`/`homDensity` (unused by the Sumner file) are left out. formal-conjectures is on another toolchain
and cannot be imported, so the definitions are checked by text.
-/

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
Note that `f` is a general mapping and is not required to be injective.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

noncomputable instance (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
    Fintype (D →g D') :=
  Fintype.ofInjective (fun f => f.toFun) (fun f g h => by cases f; cases g; congr)

end Digraph

end
