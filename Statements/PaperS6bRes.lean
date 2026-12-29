import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperOrder
import Statements.PaperS6bAgree

/-!
# Restriction of a graph to a vertex set

`restrictTo G J` (defined in `PaperOrder`) has the edges of `G` with both ends in `J`. If
`G[J]` is even-hole-free, then `restrictTo G J` is even-hole-free as a whole graph. The notions
used in Section 6 that are taken relative to a subset of `J` (holes, paths, hub-freeness,
components, independence number, atoms, neighborhoods, brambles, routes and the hypotheses of
the local lemmas) agree for `G` and `restrictTo G J`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Res

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : Finset V}

theorem restrictTo_adj {u v : V} : (restrictTo G J).Adj u v ↔ G.Adj u v ∧ u ∈ J ∧ v ∈ J :=
  restrict_adj G J

theorem restrictTo_adj_of_mem {u v : V} (hu : u ∈ J) (hv : v ∈ J) :
    (restrictTo G J).Adj u v ↔ G.Adj u v :=
  adj_in G J hu hv

/-- The restricted graph has the edges of `G` inside `J`. -/
theorem agree_restrictTo (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :
    AgreeOn (restrictTo G J) G J :=
  fun _ hu _ hv => restrictTo_adj_of_mem hu hv

theorem rim_restrictTo {S : Finset V} (sub : S ⊆ J) {p : ℕ → V} {n : ℕ} :
    Rim (restrictTo G J) S p n ↔ Rim G S p n :=
  ⟨agree_rim ((agree_restrictTo G J).mono sub), agree_rim ((agree_restrictTo G J).symm.mono sub)⟩

/-- If `G[J]` is even-hole-free, the restricted graph is even-hole-free. -/
theorem evenHoleFree_restrictTo (free : EvenHoleFreeOn G J) : EvenHoleFree (restrictTo G J) := by
  apply (evenHoleFree_iff (restrictTo G J)).mpr
  intro p n hole even
  have long := hole.long
  have inJ : ∀ i < n, p i ∈ J := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with zero | pos
    · subst zero
      have e : (restrictTo G J).Adj (p 0) (p 1) :=
        (hole.pair 0 1 (by omega) (by omega)).2.mpr (Or.inl rfl)
      exact (restrictTo_adj.mp e).2.1
    · have e : (restrictTo G J).Adj (p (i - 1)) (p i) :=
        (hole.pair (i - 1) i (by omega) hi).2.mpr (Or.inl (by omega))
      exact (restrictTo_adj.mp e).2.2
  exact free p n ⟨long, inJ, fun i j ij jn => ⟨(hole.pair i j ij jn).1,
    (restrictTo_adj_of_mem (inJ i (Nat.lt_trans ij jn)) (inJ j jn)).symm.trans
      (hole.pair i j ij jn).2⟩⟩ even

theorem evenHoleFreeOn_restrictTo {S : Finset V} (sub : S ⊆ J) :
    EvenHoleFreeOn (restrictTo G J) S ↔ EvenHoleFreeOn G S :=
  ⟨agree_ehfOn ((agree_restrictTo G J).mono sub), agree_ehfOn ((agree_restrictTo G J).symm.mono sub)⟩

theorem hubFree_restrictTo {S : Finset V} (sub : S ⊆ J) :
    HubFree (restrictTo G J) S ↔ HubFree G S :=
  ⟨agree_hubFree ((agree_restrictTo G J).mono sub), agree_hubFree ((agree_restrictTo G J).symm.mono sub)⟩

theorem onPath_restrictTo {S : Finset V} (sub : S ⊆ J) {p : ℕ → V} {n : ℕ} :
    OnPath (restrictTo G J) S p n ↔ OnPath G S p n :=
  ⟨agree_onPath ((agree_restrictTo G J).mono sub), agree_onPath ((agree_restrictTo G J).symm.mono sub)⟩

theorem joined_restrictTo {S : Finset V} (sub : S ⊆ J) :
    Joined (restrictTo G J) S ↔ Joined G S :=
  ⟨agree_joined ((agree_restrictTo G J).mono sub), agree_joined ((agree_restrictTo G J).symm.mono sub)⟩

theorem piece_restrictTo {S C : Finset V} (sub : S ⊆ J) :
    Piece (restrictTo G J) S C ↔ Piece G S C :=
  ⟨agree_piece ((agree_restrictTo G J).mono sub), agree_piece ((agree_restrictTo G J).symm.mono sub)⟩

theorem region_restrictTo {S : Finset V} (sub : S ⊆ J) (x : V) :
    region (restrictTo G J) S x = region G S x :=
  agree_region ((agree_restrictTo G J).mono sub) x

theorem independent_restrictTo {S : Finset V} (sub : S ⊆ J) :
    Independent (restrictTo G J) S ↔ Independent G S :=
  ⟨agree_independent ((agree_restrictTo G J).mono sub), agree_independent ((agree_restrictTo G J).symm.mono sub)⟩

theorem alpha_restrictTo {S : Finset V} (sub : S ⊆ J) :
    alpha (restrictTo G J) S = alpha G S :=
  agree_alpha ((agree_restrictTo G J).mono sub)

theorem isComplete_restrictTo {S : Finset V} (sub : S ⊆ J) :
    IsComplete (restrictTo G J) S ↔ IsComplete G S :=
  ⟨agree_isComplete ((agree_restrictTo G J).mono sub), agree_isComplete ((agree_restrictTo G J).symm.mono sub)⟩

theorem isAtom_restrictTo {A : Finset V} (sub : A ⊆ J) :
    IsAtom (restrictTo G J) A ↔ IsAtom G A :=
  ⟨agree_isAtom ((agree_restrictTo G J).mono sub), agree_isAtom ((agree_restrictTo G J).symm.mono sub)⟩

theorem nbhdIn_restrictTo {S : Finset V} (sub : S ⊆ J) {a : V} (ha : a ∈ J) :
    nbhdIn (restrictTo G J) S a = nbhdIn G S a :=
  agree_nbhdIn (agree_restrictTo G J) sub ha

theorem outsideIn_restrictTo {S : Finset V} (sub : S ⊆ J) {a : V} (ha : a ∈ J) :
    outsideIn (restrictTo G J) S a = outsideIn G S a :=
  agree_outsideIn (agree_restrictTo G J) sub ha

theorem closedNbhdIn_restrictTo {S : Finset V} (sub : S ⊆ J) {a : V} (ha : a ∈ J) :
    closedNbhdIn (restrictTo G J) S a = closedNbhdIn G S a :=
  agree_closedNbhdIn (agree_restrictTo G J) sub ha

theorem rimSet_restrictTo {S C : Finset V} (sub : S ⊆ J) (subC : C ⊆ J) :
    rim (restrictTo G J) S C = rim G S C :=
  agree_rimSet (agree_restrictTo G J) sub subC

theorem closedSetNbhdIn_restrictTo {S C : Finset V} (sub : S ⊆ J) (subC : C ⊆ J) :
    closedSetNbhdIn (restrictTo G J) S C = closedSetNbhdIn G S C :=
  agree_closedSetNbhdIn (agree_restrictTo G J) sub subC

theorem bramble_restrictTo {S : Finset V} (sub : S ⊆ J) {F : Finset V → Prop} :
    Bramble (restrictTo G J) S F ↔ Bramble G S F :=
  ⟨agree_bramble ((agree_restrictTo G J).mono sub), agree_bramble ((agree_restrictTo G J).symm.mono sub)⟩

theorem far_restrictTo {C D : Finset V} (subC : C ⊆ J) (subD : D ⊆ J) :
    Far (restrictTo G J) C D ↔ Far G C D :=
  ⟨agree_far (agree_restrictTo G J) subC subD, agree_far (agree_restrictTo G J).symm subC subD⟩

/-- A route of `G` inside `J` as a route of the restricted graph; same length and vertices. -/
def toRes {W : Finset V} {x y : V} (sub : W ⊆ J) (P : Route G W x y) :
    Route (restrictTo G J) W x y :=
  ⟨P.n, P.p, (onPath_restrictTo sub).mpr P.path, P.first, P.last⟩

/-- A route of the restricted graph as a route of `G`; same length and vertices. -/
def ofRes {W : Finset V} {x y : V} (sub : W ⊆ J) (P : Route (restrictTo G J) W x y) :
    Route G W x y :=
  ⟨P.n, P.p, (onPath_restrictTo sub).mp P.path, P.first, P.last⟩

@[simp] theorem toRes_n {W : Finset V} {x y : V} (sub : W ⊆ J) (P : Route G W x y) :
    (toRes sub P).n = P.n := rfl

@[simp] theorem toRes_p {W : Finset V} {x y : V} (sub : W ⊆ J) (P : Route G W x y) :
    (toRes sub P).p = P.p := rfl

@[simp] theorem ofRes_n {W : Finset V} {x y : V} (sub : W ⊆ J)
    (P : Route (restrictTo G J) W x y) : (ofRes sub P).n = P.n := rfl

@[simp] theorem ofRes_p {W : Finset V} {x y : V} (sub : W ⊆ J)
    (P : Route (restrictTo G J) W x y) : (ofRes sub P).p = P.p := rfl

theorem namingHyp_restrictTo {a : V} :
    NamingHyp (restrictTo G J) J a ↔ NamingHyp G J a :=
  ⟨agree_namingHyp (agree_restrictTo G J), agree_namingHyp (agree_restrictTo G J).symm⟩

theorem isNeighborOrdering_restrictTo {a x y z : V} (ha : a ∈ J) :
    IsNeighborOrdering (restrictTo G J) J a x y z ↔ IsNeighborOrdering G J a x y z :=
  ⟨agree_ordering (agree_restrictTo G J) ha, agree_ordering (agree_restrictTo G J).symm ha⟩

theorem localHyp_restrictTo {a : V} :
    LocalHyp (restrictTo G J) J a ↔ LocalHyp G J a :=
  ⟨agree_localHyp (agree_restrictTo G J), agree_localHyp (agree_restrictTo G J).symm⟩

end Res

end EHFPaper
