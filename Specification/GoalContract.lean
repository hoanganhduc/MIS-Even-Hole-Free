import Specification.EHFInterfaces
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-! The statement of the main theorem: a polynomial-time algorithm that finds a maximum
independent set in every finite even-hole-free graph. This module only states it; the proof is
`EHFStack.ordered_mis_pgoal` in `OrderedGoal`. The time model is Mathlib's finite-stack Turing
machine model `Turing.TM2ComputableInPolyTime`, with finiteness also required for every stack
alphabet. -/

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

/-- Every simple graph on `Fin n` has an edge-table representation: the entry for
`(i, j)` is `decide (G.Adj i j)`. -/
def ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    LabeledGraph where
  order := n
  edge i j := decide (G.Adj i j)
  symmetric i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact G.adj_comm i j
  diagonal i := by simp

@[simp] theorem ofSimpleGraph_graph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (ofSimpleGraph G).toSimpleGraph = G := by
  ext i j
  simp [LabeledGraph.toSimpleGraph, ofSimpleGraph]

/-- Labelling loses no finite simple graph, regardless of its original vertex
type. This existence theorem concerns input representation only. -/
theorem every_finite_graph_represented {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ g : LabeledGraph, ∃ e : V ≃ Fin g.order,
      ∀ u v : V, g.toSimpleGraph.Adj (e u) (e v) ↔ G.Adj u v := by
  classical
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  refine ⟨ofSimpleGraph H, e, ?_⟩
  intro u v
  rw [ofSimpleGraph_graph]
  change G.Adj (e.symm (e u)) (e.symm (e v)) ↔ G.Adj u v
  simp

/-- The row-major index of `(i,j)` is `j + order * i`. -/
def matrixBits (g : LabeledGraph) : Bits :=
  List.ofFn fun p : Fin (g.order * g.order) =>
    g.edge (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Unary order, a zero delimiter, then exactly `order^2` adjacency bits.
The input length is therefore quadratic in the number of vertices. -/
def encodeGraph (g : LabeledGraph) : Bits :=
  List.replicate g.order true ++ false :: matrixBits g

/-- A terminating unary header parser. Missing delimiters are rejected. -/
def readHeader : Bits → Option (ℕ × Bits)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => do
      let (n, payload) ← readHeader rest
      pure (n + 1, payload)

@[simp] theorem readHeader_prefix (n : ℕ) (payload : Bits) :
    readHeader (List.replicate n true ++ false :: payload) = some (n, payload) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readHeader, ih]

@[simp] theorem readHeader_encodeGraph (g : LabeledGraph) :
    readHeader (encodeGraph g) = some (g.order, matrixBits g) := by
  exact readHeader_prefix g.order (matrixBits g)

@[simp] theorem matrixBits_length (g : LabeledGraph) :
    (matrixBits g).length = g.order * g.order := by
  simp [matrixBits]

@[simp] theorem encodeGraph_length (g : LabeledGraph) :
    (encodeGraph g).length = g.order + 1 + g.order * g.order := by
  simp [encodeGraph, Nat.add_comm, Nat.add_left_comm]

/-- Each bit in the payload is the actual corresponding adjacency entry. -/
theorem matrixBits_entry (g : LabeledGraph) (i j : Fin g.order) :
    (matrixBits g)[(finProdFinEquiv (i, j)).val]'(by
      rw [matrixBits_length]
      exact (finProdFinEquiv (i, j)).isLt) = g.edge i j := by
  unfold matrixBits
  rw [List.getElem_ofFn]
  change g.edge (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = g.edge i j
  rw [Equiv.symm_apply_apply]

/-- Distinct labelled graphs have distinct input words. -/
theorem encodeGraph_injective : Function.Injective encodeGraph := by
  intro g h he
  have hp := congrArg readHeader he
  simp only [readHeader_encodeGraph, Option.some.injEq, Prod.mk.injEq] at hp
  cases g with
  | mk n edge symmetric diagonal =>
    cases h with
    | mk m edge' symmetric' diagonal' =>
      obtain ⟨hn, hm⟩ := hp
      dsimp only at hn
      cases hn
      unfold matrixBits at hm
      have heq : edge = edge' := by
        funext i j
        have hv := congrFun (List.ofFn_injective hm) (finProdFinEquiv (i, j))
        simpa only [Equiv.symm_apply_apply] using hv
      cases heq
      rfl

/-- A subset is encoded by its length-`order` characteristic vector. -/
def encodeSet (g : LabeledGraph) (I : Finset (Fin g.order)) : Bits :=
  List.ofFn fun v : Fin g.order => decide (v ∈ I)

@[simp] theorem encodeSet_length (g : LabeledGraph) (I : Finset (Fin g.order)) :
    (encodeSet g I).length = g.order := by
  simp [encodeSet]

theorem encodeSet_injective (g : LabeledGraph) : Function.Injective (encodeSet g) := by
  intro I J h
  have he := List.ofFn_injective h
  ext v
  have hv := congrFun he v
  exact of_decide_eq_true (by simpa using hv)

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
