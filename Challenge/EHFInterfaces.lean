import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

namespace EHFInterfaces
open Finset
variable {V : Type*}

/-- Consecutiveness on a cyclically indexed list of `n` distinct vertices. -/
def CycleConsecutive (n : ℕ) (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

/-- `G` has an induced cycle on `n` distinct vertices, adjacent iff cyclically consecutive. -/
def InducedCycle (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ CycleConsecutive n i j

/-- `G` is even-hole-free: no hole (induced cycle of length at least four) has even length. -/
def EvenHoleFree (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ¬ InducedCycle G n

section Finite
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A finite independent set of `G`. -/
def Independent (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

end Finite
end EHFInterfaces
