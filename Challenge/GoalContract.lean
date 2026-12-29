import Challenge.EHFInterfaces
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

namespace RootGoal

abbrev Bits := List Bool

/-- A finite simple graph on the explicitly labelled vertices `Fin order`.
The edge table contains one bit per ordered pair, with symmetric off-diagonal
entries and a zero diagonal. -/
structure LabeledGraph where
  order : ℕ
  edge : Fin order → Fin order → Bool
  symmetric : ∀ i j, edge i j = edge j i
  diagonal : ∀ i, edge i i = false

def LabeledGraph.toSimpleGraph (g : LabeledGraph) : SimpleGraph (Fin g.order) where
  Adj i j := g.edge i j = true
  symm := ⟨by
    intro i j hij
    rwa [g.symmetric j i]⟩
  loopless := ⟨by
    intro i hii
    simp [g.diagonal i] at hii⟩

/-- The row-major index of `(i,j)` is `j + order * i`. -/
def matrixBits (g : LabeledGraph) : Bits :=
  List.ofFn fun p : Fin (g.order * g.order) =>
    g.edge (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Unary order, a zero delimiter, then exactly `order^2` adjacency bits.
The input length is therefore quadratic in the number of vertices. -/
def encodeGraph (g : LabeledGraph) : Bits :=
  List.replicate g.order true ++ false :: matrixBits g

/-- A subset is encoded by its length-`order` characteristic vector. -/
def encodeSet (g : LabeledGraph) (I : Finset (Fin g.order)) : Bits :=
  List.ofFn fun v : Fin g.order => decide (v ∈ I)

abbrev EvenHoleFree (g : LabeledGraph) : Prop :=
  EHFInterfaces.EvenHoleFree g.toSimpleGraph

abbrev Independent (g : LabeledGraph) (I : Finset (Fin g.order)) : Prop :=
  EHFInterfaces.Independent g.toSimpleGraph I

/-- The output represents an actual independent set of maximum cardinality.
The comparison is against every independent vertex subset, with no weights or
subclass hypotheses. -/
def MaximumOutput (g : LabeledGraph) (output : Bits) : Prop :=
  ∃ I : Finset (Fin g.order), output = encodeSet g I ∧ Independent g I ∧
    ∀ J : Finset (Fin g.order), Independent g J → J.card ≤ I.card

/-- A single finite machine computing a total bitstring function in a single
uniform polynomial bound. `Finite` for every alphabet excludes arbitrary
infinite symbols on auxiliary stacks. The input and output encodings are
literally the bitstrings themselves. -/
def PolyTime (f : Bits → Bits) : Prop :=
  ∃ computation : Turing.TM2ComputableInPolyTime
      (id : Bits → Bits) (id : Bits → Bits) f,
    ∀ k : computation.tm.K, Finite (computation.tm.Γ k)

/-- The main statement. One total machine and one polynomial work on every input word;
the output must be a maximum independent set for every even-hole-free graph. Nothing is
required of the output on other inputs. -/
def PGoal : Prop :=
  ∃ algorithm : Bits → Bits, PolyTime algorithm ∧
    ∀ g : LabeledGraph, EvenHoleFree g → MaximumOutput g (algorithm (encodeGraph g))

end RootGoal
