import Proof.OrderedGoal
import Proof.CoveredHub
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The definitions of the paper

One definition for every graph notion that Sections 1-4 of `paper.tex` define and
that a statement of Sections 2-5 uses. Graphs are `G : SimpleGraph V` on a finite
type; an induced subgraph is given by its vertex set `J : Finset V`. A notion that
`OrderedGoal`, `CoveredHub` or `EHFInterfaces` already define in exactly the form of
the paper is reused through an `abbrev`. No result of the paper is stated here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Section 2.1: graph terms (paper.tex 567-600) -/

section Notation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 2.1, paper.tex 576. The neighborhood `N_G(v)`: all vertices adjacent to `v`.
This is `EHFExchange.nbhd` (OrderedGoal 690). -/
abbrev openNbhd (v : V) : Finset V := nbhd G v

/-- Sec. 2.1, paper.tex 577. The closed neighborhood `N_G[v] = N_G(v) ∪ {v}`. -/
def closedNbhd (v : V) : Finset V := insert v (nbhd G v)

/-- Sec. 2.1, paper.tex 576. The neighborhood `N_J(v)` of `v` in the subgraph induced by `J`. -/
def nbhdIn (J : Finset V) (v : V) : Finset V := J ∩ nbhd G v

/-- Sec. 2.1, paper.tex 577. The closed neighborhood `N_J[v]` in the subgraph induced by `J`. -/
def closedNbhdIn (J : Finset V) (v : V) : Finset V := insert v (J ∩ nbhd G v)

/-- Sec. 2.1, paper.tex 572. The vertex set of `J - N_J[v]`: the vertices of `J` other than `v`
and not adjacent to `v`. `EHFExchange.exterior` (OrderedGoal 693) is the case `J = univ`. -/
abbrev outsideIn (J : Finset V) (v : V) : Finset V := J ∩ exterior G v

/-- Sec. 2.1, paper.tex 578. The neighborhood `N_G(S)`: the vertices outside `S` with a neighbor
in `S`. This is `EHFExchange.setNbhd` (OrderedGoal 696). -/
abbrev setNbhdOf (S : Finset V) : Finset V := setNbhd G S

/-- Sec. 2.1, paper.tex 578. The neighborhood `N_J(S)` in the subgraph induced by `J`.
This is `EHFAvoidance.rim G J S` (OrderedGoal 2498). -/
abbrev setNbhdIn (J S : Finset V) : Finset V := rim G J S

/-- Sec. 2.1, paper.tex 578. The closed neighborhood `N_G[S] = S ∪ N_G(S)`. -/
def closedSetNbhd (S : Finset V) : Finset V := S ∪ setNbhd G S

/-- Sec. 2.1, paper.tex 578. The closed neighborhood `N_J[S] = S ∪ N_J(S)`. -/
def closedSetNbhdIn (J S : Finset V) : Finset V := S ∪ rim G J S

/-- Sec. 2.1, paper.tex 574. A vertex set is connected when it is nonempty and induces a
connected graph. This is `EHFAvoidance.Joined` (OrderedGoal 3226). -/
abbrev IsConnectedSet (S : Finset V) : Prop := Joined G S

/-- Sec. 2.1, paper.tex 573. `C` is (the vertex set of) a component of the subgraph induced by
`J`: a connected subset of `J` closed under adjacency inside `J`. This is `EHFAvoidance.Piece`
(OrderedGoal 3229). -/
abbrev IsComponent (J C : Finset V) : Prop := Piece G J C

/-- Sec. 2.1, paper.tex 573. The component of the subgraph induced by `J` that contains `x`
(empty if `x ∉ J`). This is `EHFMinimumEdge.region` (OrderedGoal 1700). -/
abbrev componentOf (J : Finset V) (x : V) : Finset V := region G J x

/-- Sec. 2.1, paper.tex 582. `X` is complete to `Y`: every vertex of `X` is adjacent to every
vertex of `Y`. The sets are then disjoint. -/
def CompleteTo (X Y : Finset V) : Prop := ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y

/-- Sec. 2.1, paper.tex 582. `X` is anticomplete to `Y`: no edge joins them. The paper uses the
word for disjoint sets only; disjointness is not part of this predicate, so for example `{v}`
is anticomplete to itself, and statements that need disjointness state it separately
(`EHFAvoidance.Far`, OrderedGoal 4600, is the conjunction). This is
`EHFInterfaces.Anticomplete`. -/
abbrev AnticompleteTo (X Y : Finset V) : Prop := Anticomplete G X Y

/-- Sec. 2.1, paper.tex 583. The vertex `v` is complete to `Y`. -/
def VertexCompleteTo (v : V) (Y : Finset V) : Prop := ∀ y ∈ Y, G.Adj v y

/-- Sec. 2.1, paper.tex 583. The vertex `v` is anticomplete to `Y`; as for `AnticompleteTo`,
`v ∈ Y` is not excluded. -/
def VertexAnticompleteTo (v : V) (Y : Finset V) : Prop := ∀ y ∈ Y, ¬ G.Adj v y

/-- Sec. 2.1, paper.tex 585. A clique: a set of pairwise adjacent vertices. This is
`EHFAvoidance.IsComplete` (OrderedGoal 13968). -/
abbrev IsClique (C : Finset V) : Prop := IsComplete G C

/-- Sec. 3.2, paper.tex 918-921 and 1457. A maximal clique of the subgraph induced by `J`. -/
def IsMaximalClique (J C : Finset V) : Prop :=
  C ⊆ J ∧ IsComplete G C ∧ ∀ D, D ⊆ J → IsComplete G D → C ⊆ D → D = C

/-- Sec. 1, paper.tex 230. An independent set: pairwise nonadjacent vertices. This is
`EHFInterfaces.Independent`. -/
abbrev IsIndependent (I : Finset V) : Prop := Independent G I

/-- Sec. 2.1, paper.tex 586-588. The independence number `α_G(S) = α(G[S])` of the subgraph
induced by `S`; for `Y ⊆ J` the number `α_J(Y)` of the paper is `indepNumber G Y`. This is
`EHFInterfaces.alpha`. -/
abbrev indepNumber (S : Finset V) : ℕ := alpha G S

/-- Sec. 1, paper.tex 232-233. `I` is a maximum independent set of the subgraph induced by `S`. -/
def IsMaximumIndependent (S I : Finset V) : Prop :=
  I ⊆ S ∧ Independent G I ∧ I.card = alpha G S

/-- Sec. 3.1, paper.tex 843 and 430. Some maximum independent set of the subgraph induced by `S`
contains no vertex of `A`. -/
def HasMaximumAvoiding (S A : Finset V) : Prop :=
  ∃ I, IsMaximumIndependent G S I ∧ Disjoint I A

/-- Sec. 2.1, paper.tex 591-593. `p 0, …, p n` is an induced path of length `n` in the subgraph
induced by `J`; `n = 0` is allowed. This is `EHFAvoidance.OnPath G J p (n+1)` (OrderedGoal 4040). -/
abbrev IsPath (J : Finset V) (p : ℕ → V) (n : ℕ) : Prop := OnPath G J p (n + 1)

/-- Sec. 2.1, paper.tex 591. An induced `xy`-path of the subgraph induced by `J`, with its
length `n`. This is `EHFAvoidance.Route` (OrderedGoal 8238). -/
abbrev PathBetween (J : Finset V) (x y : V) := Route G J x y

/-- Sec. 2.1, paper.tex 573. The vertex set of the path `p 0, …, p n`. -/
abbrev pathVertices (p : ℕ → V) (n : ℕ) : Finset V := pathPortion p 0 (n + 1)

/-- Sec. 2.1, paper.tex 594. The interior of the path `p 0, …, p n`: all vertices but the ends. -/
abbrev pathInterior (p : ℕ → V) (n : ℕ) : Finset V := pathPortion p 1 n

/-- Sec. 2.1, paper.tex 596. The subpath `uPv` of `p` from `u = p i` to `v = p j`, in either
direction: its `k`-th vertex is `p (i + k)` if `i ≤ j` and `p (i - k)` otherwise; its length is
`subpathLength i j`. -/
def subpath (p : ℕ → V) (i j : ℕ) : ℕ → V := fun k => if i ≤ j then p (i + k) else p (i - k)

/-- Sec. 2.1, paper.tex 596. The length of the subpath from position `i` to position `j`. -/
def subpathLength (i j : ℕ) : ℕ := if i ≤ j then j - i else i - j

/-- Sec. 2.1, paper.tex 598. An `X`-`Y` path: its first vertex is its only vertex in `X` and
its last vertex is its only vertex in `Y`. -/
def IsSetPath {J : Finset V} {x y : V} (X Y : Finset V) (P : Route G J x y) : Prop :=
  (∀ i ≤ P.n, P.p i ∈ X ↔ i = 0) ∧ (∀ i ≤ P.n, P.p i ∈ Y ↔ i = P.n)

/-- Sec. 1, paper.tex 235. A hole of the subgraph induced by `J`: an induced cycle
`p 0, …, p (n-1)` with `n ≥ 4`. This is `EHFAvoidance.Rim` (OrderedGoal 17700). -/
abbrev IsHole (J : Finset V) (p : ℕ → V) (n : ℕ) : Prop := Rim G J p n

/-- Sec. 1, paper.tex 238. A hole of even length. -/
def IsEvenHole (J : Finset V) (p : ℕ → V) (n : ℕ) : Prop := Rim G J p n ∧ Even n

/-- Sec. 1, paper.tex 238. The subgraph induced by `J` has no hole of even length. For
`J = univ` this is `EHFInterfaces.EvenHoleFree G`, see `evenHoleFree_iff`. -/
def EvenHoleFreeOn (J : Finset V) : Prop := ∀ p n, Rim G J p n → ¬ Even n

/-- Sec. 1, paper.tex 254. The subgraph induced by `J` is chordal: it has no hole. -/
def ChordalOn (J : Finset V) : Prop := ∀ p n, ¬ Rim G J p n

/-- Lemmas 4.6-4.7, paper.tex 925, 1457, 1486. The subgraph induced by `J` has an induced cycle
`a b c d` of length four. -/
def HasInducedFourCycle (J : Finset V) : Prop :=
  ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J, a ≠ c ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d

/-- Lemmas 4.6-4.7, paper.tex 925, 1457, 1486. The hypothesis "no induced four-cycle". -/
def NoInducedFourCycle (J : Finset V) : Prop := ¬ HasInducedFourCycle G J

end Notation

/-! ## Section 2.2: configurations (paper.tex 603-647) -/

section Configurations

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 2.2, paper.tex 607. A theta with ends `s` and `t` in the subgraph induced by `J`: three
induced `st`-paths of length at least two whose interiors are pairwise disjoint and joined by
no edge. These are its constituent paths (paper.tex 617). -/
def IsTheta (J : Finset V) (s t : V) : Prop :=
  ∃ P : Fin 3 → Route G J s t, (∀ i, 2 ≤ (P i).n) ∧
    ∀ i j, i ≠ j → ∀ k l, 0 < k → k < (P i).n → 0 < l → l < (P j).n →
      (P i).p k ≠ (P j).p l ∧ ¬ G.Adj ((P i).p k) ((P j).p l)

/-- Sec. 2.2, paper.tex 607. The subgraph induced by `J` contains a theta. -/
def HasTheta (J : Finset V) : Prop := ∃ s t, IsTheta G J s t

/-- Sec. 2.2, paper.tex 608-610. A pyramid of the subgraph induced by `J` with apex `a` and base
`b 0, b 1, b 2`. This is `EHFAvoidance.Pyramid` (OrderedGoal 7160), where `leg i` is the `i`-th
constituent path without the apex, so that this path has length `(leg i).n + 1`. -/
def IsPyramid (J : Finset V) (a : V) (b : Fin 3 → V) : Prop :=
  ∃ P : Pyramid G J a, ∀ i, (P.leg i).p (P.leg i).n = b i

/-- Sec. 2.2, paper.tex 608. The subgraph induced by `J` contains a pyramid. -/
def HasPyramid (J : Finset V) : Prop := ∃ a b, IsPyramid G J a b

/-- Sec. 2.2, paper.tex 617. The length of the `i`-th constituent path of a pyramid. -/
def pyramidPathLength {J : Finset V} {a : V} (P : Pyramid G J a) (i : Fin 3) : ℕ :=
  (P.leg i).n + 1

/-- Sec. 2.2, paper.tex 618. A constituent path of a pyramid is short: it has length one. -/
def IsShortPath {J : Finset V} {a : V} (P : Pyramid G J a) (i : Fin 3) : Prop :=
  (P.leg i).n = 0

/-- Sec. 2.2, paper.tex 618. A constituent path of a pyramid is long: its length is not one. -/
def IsLongPath {J : Finset V} {a : V} (P : Pyramid G J a) (i : Fin 3) : Prop :=
  0 < (P.leg i).n

/-- The condition shared by prisms and near-prisms: three pairwise disjoint induced paths
`P i` from `a i` to `b i`, where the only edges between two of them join their first vertices
or their last vertices. -/
def PrismPaths (J : Finset V) (a b : Fin 3 → V) (P : (i : Fin 3) → Route G J (a i) (b i)) :
    Prop :=
  ∀ i j, i ≠ j → ∀ k ≤ (P i).n, ∀ l ≤ (P j).n,
    (P i).p k ≠ (P j).p l ∧
      (G.Adj ((P i).p k) ((P j).p l) ↔ (k = 0 ∧ l = 0) ∨ (k = (P i).n ∧ l = (P j).n))

/-- Sec. 2.2, paper.tex 613. A prism of the subgraph induced by `J`: two disjoint triangles
`a 0, a 1, a 2` and `b 0, b 1, b 2` and three disjoint paths joining `a i` to `b i`, with no
further edges. -/
def IsPrism (J : Finset V) (a b : Fin 3 → V) : Prop :=
  ∃ P : (i : Fin 3) → Route G J (a i) (b i), PrismPaths G J a b P ∧ ∀ i, 0 < (P i).n

/-- Sec. 2.2, paper.tex 615. A near-prism: as a prism, except that at most one of the three
paths may have length zero, in which case the two triangles share its vertex. -/
def IsNearPrism (J : Finset V) (a b : Fin 3 → V) : Prop :=
  ∃ P : (i : Fin 3) → Route G J (a i) (b i), PrismPaths G J a b P ∧
    ∀ i j, i ≠ j → 0 < (P i).n ∨ 0 < (P j).n

/-- Sec. 2.2, paper.tex 613. The subgraph induced by `J` contains a prism. -/
def HasPrism (J : Finset V) : Prop := ∃ a b, IsPrism G J a b

/-- Sec. 2.2, paper.tex 615. The subgraph induced by `J` contains a near-prism. -/
def HasNearPrism (J : Finset V) : Prop := ∃ a b, IsNearPrism G J a b

/-- Sec. 2.2, paper.tex 620. The neighbors of `c` on the cycle `p 0, …, p (n-1)`. -/
def rimNeighbors (p : ℕ → V) (n : ℕ) (c : V) : Finset V :=
  ((Finset.range n).image p).filter (fun u => G.Adj c u)

/-- Sec. 2.2, paper.tex 620. A wheel of the subgraph induced by `J`: a hole `p 0, …, p (n-1)`,
the rim, and a vertex `c` of `J` outside it, the center, with at least three neighbors on the
rim. -/
def IsWheel (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V) : Prop :=
  Rim G J p n ∧ c ∈ J ∧ (∀ i < n, c ≠ p i) ∧ 3 ≤ (rimNeighbors G p n c).card

/-- Sec. 2.2, paper.tex 621. An even wheel: the center has an even number of neighbors on the
rim. -/
def IsEvenWheel (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V) : Prop :=
  IsWheel G J p n c ∧ Even (rimNeighbors G p n c).card

/-- Sec. 2.2, paper.tex 621. The subgraph induced by `J` contains an even wheel. -/
def HasEvenWheel (J : Finset V) : Prop := ∃ p n c, IsEvenWheel G J p n c

/-- Sec. 2.2, paper.tex 624. The set `S` induces a path on three vertices. -/
def InducesPathThree (S : Finset V) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ S = {x, y, z} ∧
    G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z

/-- Sec. 2.2, paper.tex 624. The set `S` induces the disjoint union of an edge and a vertex. -/
def InducesEdgeAndVertex (S : Finset V) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ S = {x, y, z} ∧
    G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z

/-- Sec. 2.2, paper.tex 624. A proper wheel: a wheel in which the neighbors of the center on the
rim induce neither a three-vertex path nor the disjoint union of an edge and a vertex. -/
def IsProperWheel (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V) : Prop :=
  IsWheel G J p n c ∧ ¬ InducesPathThree G (rimNeighbors G p n c) ∧
    ¬ InducesEdgeAndVertex G (rimNeighbors G p n c)

/-- Sec. 2.2, paper.tex 635. `v` is the center of a proper wheel of the subgraph induced by `J`. -/
def IsProperWheelCenter (J : Finset V) (v : V) : Prop := ∃ p n, IsProperWheel G J p n v

/-- Sec. 2.2, paper.tex 626-634. `v` is a loaded pyramid corner of the subgraph induced by `J`:
a base vertex of a pyramid whose constituent path is an edge, together with a path as in
conditions (1)-(3). This is `EHFHub.LoadedCorner` (CoveredHub 53), built from `ShortPyramid`
(CoveredHub 18) and `Loads` (CoveredHub 42). -/
abbrev IsLoadedPyramidCorner (J : Finset V) (v : V) : Prop := EHFHub.LoadedCorner G J v

/-- Sec. 2.2, paper.tex 626-634. A loaded pyramid of the subgraph induced by `J` with corner `v`:
the pyramid `S` together with the path `g 0, …, g d`, where either long constituent path of `S`
may play the role of `P_1`: `EHFHub.Loads` (CoveredHub 42) holds for `S` or for the same
pyramid with its two long paths interchanged. -/
def IsLoadedPyramid {J : Finset V} {a b₁ v b₃ : V} (S : EHFHub.ShortPyramid G J a b₁ v b₃)
    (g : ℕ → V) (d : ℕ) : Prop :=
  EHFHub.Loads G S g d ∨
    ∃ S' : EHFHub.ShortPyramid G J a b₃ v b₁,
      S'.n₁ = S.n₃ ∧ S'.q₁ = S.q₃ ∧ S'.n₃ = S.n₁ ∧ S'.q₃ = S.q₁ ∧ EHFHub.Loads G S' g d

/-- Sec. 2.2, paper.tex 635. A hub of the subgraph induced by `J`: the center of a proper wheel
or a loaded pyramid corner. -/
def IsHub (J : Finset V) (v : V) : Prop :=
  IsProperWheelCenter G J v ∨ EHFHub.LoadedCorner G J v

/-- Sec. 2.2, paper.tex 636. The subgraph induced by `J` is hub-free. -/
def HubFree (J : Finset V) : Prop := ∀ v ∈ J, ¬ IsHub G J v

end Configurations

/-! ## Section 2.3: clique cutsets, brambles, tree decompositions (paper.tex 768-784) -/

section Decompositions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 2.3, paper.tex 770. A clique cutset of the subgraph induced by `J`: a clique whose
deletion leaves at least two components. -/
def IsCliqueCutset (J C : Finset V) : Prop :=
  C ⊆ J ∧ IsComplete G C ∧
    ∃ D₁ D₂, Piece G (J \ C) D₁ ∧ Piece G (J \ C) D₂ ∧ D₁ ≠ D₂

/-- Sec. 2.3, paper.tex 770-774. The subgraph induced by `A` is a (nonempty) atom: it has no
clique cutset. `EHFAvoidance.Atom` (OrderedGoal 14646) requires instead that `A` is connected
and that `A \ C` is connected for every clique `C ⊆ A` whose deletion leaves a nonempty set. -/
def IsAtom (A : Finset V) : Prop := A.Nonempty ∧ ∀ C, ¬ IsCliqueCutset G A C

/-- Sec. 2.3, paper.tex 778. Two vertex sets touch: they intersect or an edge joins them. -/
def Touch (X Y : Finset V) : Prop := ¬ Disjoint X Y ∨ ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

/-- Sec. 2.3, paper.tex 779. A bramble of the subgraph induced by `J`: a family of pairwise
touching connected vertex sets. This is `EHFAvoidance.Bramble` (OrderedGoal 3319). -/
abbrev IsBramble (J : Finset V) (F : Finset V → Prop) : Prop := Bramble G J F

/-- Sec. 2.3, paper.tex 780. The set `S` hits the bramble `F`: it meets every member. This is
`EHFAvoidance.Hits` (OrderedGoal 3323). -/
abbrev HitsBramble (F : Finset V → Prop) (S : Finset V) : Prop := Hits F S

/-- Sec. 2.3, paper.tex 781-783. A tree decomposition of the subgraph induced by `J` on the tree
`tree` with node set `ι`: every node has a bag of vertices of `J`, the nodes whose bags contain
a given vertex induce a nonempty subtree, and every edge has both ends in some bag. The tree is
finite, as all graphs of the paper (paper.tex 570). -/
structure TreeDecomposition (J : Finset V) (ι : Type*) where
  /-- the tree -/
  tree : SimpleGraph ι
  /-- the bag of a node -/
  bag : ι → Finset V
  isTree : tree.IsTree
  bag_sub : ∀ t, bag t ⊆ J
  vertex : ∀ v ∈ J, (tree.induce {t | v ∈ bag t}).Connected
  edge : ∀ u ∈ J, ∀ v ∈ J, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  finite : Finite ι

/-- Sec. 2.3, paper.tex 784. The adhesion of the tree edge `s t`: the intersection of its end
bags. -/
def TreeDecomposition.adhesion {J : Finset V} {ι : Type*} (D : TreeDecomposition G J ι)
    (s t : ι) : Finset V := D.bag s ∩ D.bag t

end Decompositions

/-! ## Sections 1.3, 3.1 and 4.2: the set `U(x,r)` and covered vertices -/

section Union

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eq. (1), paper.tex 826-829, for the graph `G` itself: the union of the components of
`G - N[x]` that contain a neighbor of `r`. This is `EHFMinimumEdge.touched` (OrderedGoal 1478). -/
abbrev unionSet (x r : V) : Finset V := touched G x r

/-- Eq. (1), paper.tex 826-829, for the current graph `G[S]` of the main loop: the union of the
components of `G[S] - N[x]` that contain a neighbor of `r`. -/
def unionIn (S : Finset V) (x r : V) : Finset V :=
  ((S ∩ exterior G x).filter (fun u => G.Adj r u)).biUnion (region G (S ∩ exterior G x))

/-- Sec. 4.2, paper.tex 1236. `U` is inclusion-minimal among the sets `U(a,b)` over all ordered
pairs of adjacent vertices: it is one of these sets and no such set is a proper subset of `U`.
`EHFMinimumEdge.Smaller` (OrderedGoal 1955) says that some such set is a proper subset. -/
def MinimalUnion (U : Finset V) : Prop :=
  (∃ x r, G.Adj x r ∧ U = touched G x r) ∧ ¬ Smaller G U

/-- Sec. 1.3 and 4.2, paper.tex 453 and 1236. The vertex set `U ∪ N_G(U) ∪ {x}`. This is
`EHFMinimumEdge.host` (OrderedGoal 1944). -/
abbrev hostSet (x : V) (U : Finset V) : Finset V := host G x U

/-- Sec. 4.2, paper.tex 1224. `v` is covered in the subgraph induced by `J`: some component `C`
of `J - N_J[v]` satisfies `N_J[C] = V(J) \ {v}`. The paper speaks of a vertex of `J`, so
`v ∈ J` is part of the definition. -/
def CoveredIn (J : Finset V) (v : V) : Prop :=
  v ∈ J ∧ ∃ C, Piece G (J ∩ exterior G v) C ∧ C ∪ rim G J C = J.erase v

/-- Sec. 1.3 and 4.2, paper.tex 454 and 1225, the second form of "covered": `J - N_J[v]` is
nonempty and connected and every neighbor of `v` has a neighbor in it. This is
`EHFMinimumEdge.Covered` (OrderedGoal 1949). -/
abbrev CoveredAlt (J : Finset V) (v : V) : Prop := Covered G J v

end Union

/-! ## Section 3.2: the family of cliques, the constants, balanced separators, the search -/

section Order

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Sec. 3.2, paper.tex 925-935. The family obtained after the vertices of the list have been
processed, the last entry first. Processing `v` after the set `F`: rule (1) adds `v` to every
member it is complete to, rule (2) adds `{v} ∪ (F ∩ N(u) ∩ N(v))` for every `u ∈ F` nonadjacent
to `v`, rule (3) adds the empty set. `EHFAvoidance.cliquePool` (OrderedGoal 24098) differs: it
keeps a set of rule (2) only when it is a clique and skips repeated list entries. -/
def cliqueFamilyOfList (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Finset (Finset V)
  | [] => {∅}
  | v :: ys =>
    insert ∅ ((cliqueFamilyOfList G ys).image (poolGrow G v) ∪
      (ys.toFinset.filter (fun u => ¬ G.Adj v u)).image (poolSeed G ys.toFinset v))

/-- Sec. 3.2, paper.tex 935. The family `𝒞(J)`: the vertices of `J` are processed in decreasing
order of their labels. The label of a vertex is its position in the linear order of `V`
(paper.tex 835). -/
def cliqueFamily (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset (Finset V) :=
  cliqueFamilyOfList G (J.sort (· ≤ ·))

/-- Sec. 3.2, paper.tex 939. The function `c(t) = t + binom(t,2)`. -/
def cFun (t : ℕ) : ℕ := t + Nat.choose t 2

/-- Eq. (2), paper.tex 940-943. The constant `K = 23 (c(29) + c(2)) = 10074`. -/
def paperK : ℕ := 10074

/-- Eq. (2), paper.tex 940-943. The constant `L = 3K + 1 = 30223`. -/
def paperL : ℕ := 30223

/-- Eq. (3), paper.tex 949-953, with a general bound `k`: `Z ⊆ J` and every component `R` of
`J - Z` satisfies `α_J(B ∩ R) ≤ k`. `J - Z` may be empty or connected. -/
def BalancedFor (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (J B Z : Finset V) : Prop :=
  Z ⊆ J ∧ ∀ R, Piece G (J \ Z) R → alpha G (B ∩ R) ≤ k

/-- Eq. (3), paper.tex 949-953. `Z` is a balanced separator for `B` in the subgraph induced by
`J`: the bound is the constant `K`. -/
def IsBalancedSeparator (G : SimpleGraph V) [DecidableRel G.Adj] (J B Z : Finset V) : Prop :=
  BalancedFor G paperK J B Z

/-- Sec. 3.2, paper.tex 955. The candidates of the search: the unions of exactly
`min(K, |𝒞(J)|)` distinct members of `𝒞(J)`. -/
def searchCandidates (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :
    Finset (Finset V) :=
  ((cliqueFamily G J).powersetCard (min paperK (cliqueFamily G J).card)).image
    (fun T => T.biUnion id)

/-- Sec. 3.2, paper.tex 956-957. The increasing lists of labels of the candidates that satisfy
Eq. (3). -/
def searchPassing (G : SimpleGraph V) [DecidableRel G.Adj] (J B : Finset V) :
    Finset (List V) := by
  classical
  exact ((searchCandidates G J).filter (fun Z => IsBalancedSeparator G J B Z)).image
    (fun Z => Z.sort (· ≤ ·))

/-- Sec. 3.2, paper.tex 955-958. The search for a balanced separator for `B` in the subgraph
induced by `J`: among the passing candidates, the one whose increasing list of labels is
lexicographically least, a proper prefix first; `none` when the search fails.
`EHFAvoidance.findSeparator` (OrderedGoal 24667) is the same search over `cliquePool`. -/
def search (G : SimpleGraph V) [DecidableRel G.Adj] (J B : Finset V) : Option (Finset V) :=
  if h : (searchPassing G J B).Nonempty then some ((searchPassing G J B).min' h).toFinset
  else none

/-- Sec. 3.2, paper.tex 960-970. The new set `T` chosen in the component `D` of the remaining
vertices of `H = G[U]`: with `B = N_H(D)` and `Z` returned by the search on `H[D ∪ B]` and `B`,
it is `D ∩ Z` if this set is nonempty and `{min D}` otherwise; `none` when the search fails.
`retainBlock` is OrderedGoal 24769; `EHFAvoidance.searchBlock` (OrderedGoal 24798) is the same
choice over `cliquePool`. -/
def chooseBlock (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V) : Option (Finset V) :=
  (search G (D ∪ rim G U D) (rim G U D)).map (retainBlock D)

/-- Sec. 3.2, paper.tex 975 and 984. The components of the subgraph induced by `S` in order of
least label. This is `EHFAvoidance.scanPieces` (OrderedGoal 24855), which takes the component
of the least remaining vertex at each step (`scanPiecesAux`, OrderedGoal 24847); `scanPieces_spec`
(OrderedGoal 24894) proves that the list consists of the components of `G[S]` and partitions `S`. -/
abbrev componentsByLabel (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    List (Finset V) := scanPieces G S

/-- Sec. 3.2, paper.tex 974-986. The procedure that orders the vertices of `H = G[U]`:
`OrderRun G U q out` says that, started with the list `q` of pairs `(C,T)`, the procedure runs
until the list is empty without failure and appends the vertices `out` in this order. In each
round the first pair `(C,T)` keeps `T` if `C ∩ T ≠ ∅` and gets a new set `T` from `chooseBlock`
otherwise; then `v = min(C ∩ T)` is appended and the pair is replaced by the pairs `(C',T)` for
the components `C'` of `H[C \ {v}]` in order of least label. `EHFAvoidance.visitQueue`
(OrderedGoal 25147) is the same loop over `cliquePool`, with a step bound. -/
inductive OrderRun (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    List (Finset V × Finset V) → List V → Prop
  | done : OrderRun G U [] []
  | keep {C T : Finset V} {rest : List (Finset V × Finset V)} {out : List V}
      (meet : (C ∩ T).Nonempty)
      (run : OrderRun G U
        (queueWith (scanPieces G (C.erase ((C ∩ T).min' meet))) T ++ rest) out) :
      OrderRun G U ((C, T) :: rest) ((C ∩ T).min' meet :: out)
  | fresh {C T T' : Finset V} {rest : List (Finset V × Finset V)} {out : List V}
      (miss : C ∩ T = ∅) (found : chooseBlock G U C = some T')
      (meet : (C ∩ T').Nonempty)
      (run : OrderRun G U
        (queueWith (scanPieces G (C.erase ((C ∩ T').min' meet))) T' ++ rest) out) :
      OrderRun G U ((C, T) :: rest) ((C ∩ T').min' meet :: out)

/-- Sec. 3.2, paper.tex 974-986. The procedure, started with the components of `H = G[U]` in
order of least label, each paired with the empty set, stops without failure and produces the
ordering `ord`. -/
def ProcedureOrder (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V) :
    Prop :=
  OrderRun G U (queueWith (scanPieces G U) ∅) ord

end Order

/-! ## Section 3.3: the rooted forest and the tables (paper.tex 988-1086) -/

section Tables

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Sec. 3.3, paper.tex 999-1000. For `v = v_i` in the ordering `ord = v_1, …, v_s`, the set
`{v_i, …, v_s}` (empty if `v` does not occur). -/
def laterSet (ord : List V) (v : V) : Finset V :=
  (ord.dropWhile (fun w => decide (w ≠ v))).toFinset

/-- Sec. 3.3, paper.tex 1000. The set `D_v`: the component containing `v` of the subgraph induced
by `{v_i, …, v_s}`, where `v = v_i`. -/
def subtreeSet (G : SimpleGraph V) [DecidableRel G.Adj] (ord : List V) (v : V) : Finset V :=
  region G (laterSet ord v) v

/-- Sec. 3.3, paper.tex 1000. The set `B_v = N_H(D_v)` for `H = G[U]`. -/
def boundarySet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V) (v : V) :
    Finset V :=
  rim G U (subtreeSet G ord v)

/-- Sec. 3.3, paper.tex 1005-1006. `u` is the first vertex of the set `X` in the ordering `ord`. -/
def IsFirstOf (ord : List V) (X : Finset V) (u : V) : Prop := u ∈ X ∧ X ⊆ laterSet ord u

/-- Sec. 3.3, paper.tex 1005. The roots of the forest: the first vertices of the components of
`H = G[U]`. -/
def roots (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V) : Finset V := by
  classical
  exact U.filter (fun v => region G U v ⊆ laterSet ord v)

/-- Sec. 3.3, paper.tex 1006-1007. The set `C_v` of children of `v`: the first vertices of the
components of `H[D_v \ {v}]`. -/
def children (G : SimpleGraph V) [DecidableRel G.Adj] (ord : List V) (v : V) : Finset V := by
  classical
  exact ((subtreeSet G ord v).erase v).filter
    (fun u => region G ((subtreeSet G ord v).erase v) u ⊆ laterSet ord u)

/-- Sec. 3.3, paper.tex 1055-1058. The family `𝒫_v` of the sets `D_v ∩ N_H(T)` for the independent
sets `T ⊆ B_v`. Membership is `EHFAvoidance.Key G D_v B_v` (OrderedGoal 2176). -/
def forbiddenFamily (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (v : V) : Finset (Finset V) := by
  classical
  exact ((boundarySet G U ord v).powerset.filter (fun T => Independent G T)).image
    (fun T => subtreeSet G ord v ∩ rim G U T)

/-- Eq. (5), paper.tex 1063-1066. The set `P_u(E) = D_u ∩ (P ∪ N_H(E))` forbidden in `D_u`. -/
def projection (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V) (u : V)
    (P E : Finset V) : Finset V :=
  subtreeSet G ord u ∩ (P ∪ rim G U E)

/-- Sec. 3.3, paper.tex 1068-1070. The family obtained at each vertex by the generation procedure:
the empty set at every root, and `P_u(E)` at a child `u` of `v` for every set `P` obtained at
`v` and every permitted choice `E ⊆ {v} \ P`. -/
inductive Obtained (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V) :
    V → Finset V → Prop
  | root {v : V} (isRoot : v ∈ roots G U ord) : Obtained G U ord v ∅
  | child {v u : V} {P E : Finset V} (prev : Obtained G U ord v P)
      (isChild : u ∈ children G ord v) (allowed : E ⊆ {v} \ P) :
      Obtained G U ord u (projection G U ord u P E)

/-- Sec. 3.3, paper.tex 1073. The value `f_v(P) = α_H(D_v \ P)`. -/
def tableValue (G : SimpleGraph V) [DecidableRel G.Adj] (ord : List V) (v : V) (P : Finset V) :
    ℕ :=
  alpha G (subtreeSet G ord v \ P)

/-- Sec. 3.3, paper.tex 1075. `P ∈ 𝒬_v`: `P ∈ 𝒫_v` and some maximum independent set of
`H[D_v \ P]` avoids `A`. -/
def InQ (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V) (A : Finset V)
    (v : V) (P : Finset V) : Prop :=
  P ∈ forbiddenFamily G U ord v ∧ HasMaximumAvoiding G (subtreeSet G ord v \ P) A

/-- Sec. 3.3 and Eq. (8), paper.tex 1076 and 1628-1630. The value
`|E| + Σ_{u ∈ C_v} f_u(P_u(E))` of the choice `E` at `v`. -/
def choiceValue (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V) (v : V)
    (P E : Finset V) : ℕ :=
  E.card + ∑ u ∈ children G ord v, tableValue G ord u (projection G U ord u P E)

/-- Sec. 3.3, paper.tex 1076-1077. The table entry that the dynamic program computes at `v` for
the forbidden set `P` from the table `tbl` of the children: the largest value of a choice
`E ⊆ {v} \ P`, and the flag saying that some choice of this value avoids `A` and has a true
flag at every child. -/
def tableEntry (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (A : Finset V) (tbl : V → Finset V → ℕ × Bool) (v : V) (P : Finset V) : ℕ × Bool := by
  classical
  exact
    let kids := children G ord v
    let val : Finset V → ℕ :=
      fun E => E.card + ∑ u ∈ kids, (tbl u (projection G U ord u P E)).1
    let choices : Finset (Finset V) := ({v} \ P).powerset
    (choices.sup val,
      decide (∃ E ∈ choices, val E = choices.sup val ∧ Disjoint E A ∧
        ∀ u ∈ kids, (tbl u (projection G U ord u P E)).2 = true))

/-- Sec. 3.3, paper.tex 1080. The tables after the vertices of the list `todo` have been
processed, the last entry first; `todo = ord` gives the order `v_s, …, v_1`. The entry is
defined for every set `P`, not only for those generated at `v`. -/
def tablesAfter (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (A : Finset V) : List V → V → Finset V → ℕ × Bool
  | [] => fun _ _ => (0, true)
  | v :: rest =>
    Function.update (tablesAfter G U ord A rest) v
      (tableEntry G U ord A (tablesAfter G U ord A rest) v)

/-- Sec. 3.3, paper.tex 1080. The tables computed by the dynamic program along `ord`. -/
def computedTables (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (A : Finset V) : V → Finset V → ℕ × Bool :=
  tablesAfter G U ord A ord

/-- Sec. 3.3, paper.tex 1068-1080. The entry that the dynamic program stores at `v` for the key
`P`: the tables hold an entry exactly for the sets obtained at `v` by the generation procedure;
`none` for every other set. -/
def storedEntry (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (A : Finset V) (v : V) (P : Finset V) : Option (ℕ × Bool) := by
  classical
  exact if Obtained G U ord v P then some (computedTables G U ord A v P) else none

/-- Sec. 3.3, paper.tex 1086. The answer of the dynamic program: the flag of the empty set is
true at every root. -/
def tableAnswer (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (ord : List V)
    (A : Finset V) : Prop :=
  ∀ v ∈ roots G U ord, (computedTables G U ord A v ∅).2 = true

end Tables

/-! ## Section 3.1: the main loop (paper.tex 820-847) -/

section MainLoop

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Sec. 3.1, step (1), paper.tex 838-840. `(x, r)` is the ordered pair of adjacent vertices of
the current graph `G[S]` that minimizes `(|U(x,r)|, x, r)` lexicographically. -/
def IsChosenPair (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x r : V) : Prop :=
  x ∈ S ∧ r ∈ S ∧ G.Adj x r ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b →
    (unionIn G S x r).card < (unionIn G S a b).card ∨
      ((unionIn G S x r).card = (unionIn G S a b).card ∧ (x < a ∨ (x = a ∧ r ≤ b)))

/-- Sec. 3.1, paper.tex 835-847. The main loop on the input graph `G`: `MainLoop G k S I` says
that, started with the vertex set `S`, the loop makes `k` deletions, never fails, and returns
`I`. A round with an edge chooses the pair `(x,r)`, orders `H = G[U]` for `U = U(x,r)` by the
procedure of Sec. 3.2, and deletes `x` if the dynamic program answers that some maximum
independent set of `H` avoids `A = U ∩ N(r)`, and `r` otherwise. -/
inductive MainLoop (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → Finset V → Prop
  | stop (S : Finset V) (noEdge : ∀ x ∈ S, ∀ r ∈ S, ¬ G.Adj x r) : MainLoop G 0 S S
  | deleteFirst {k : ℕ} {S I : Finset V} {x r : V} {ord : List V}
      (pair : IsChosenPair G S x r) (order : ProcedureOrder G (unionIn G S x r) ord)
      (yes : tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r))
      (rest : MainLoop G k (S.erase x) I) : MainLoop G (k + 1) S I
  | deleteSecond {k : ℕ} {S I : Finset V} {x r : V} {ord : List V}
      (pair : IsChosenPair G S x r) (order : ProcedureOrder G (unionIn G S x r) ord)
      (no : ¬ tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r))
      (rest : MainLoop G k (S.erase r) I) : MainLoop G (k + 1) S I

/-- Sec. 3.1, paper.tex 835-847. The algorithm on the input graph `G` returns `I` after `k`
deletions. -/
def AlgorithmReturns (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (I : Finset V) : Prop :=
  MainLoop G k Finset.univ I

end MainLoop

/-! ## Section 1: notions of the introduction (paper.tex 249, 293, 299, 315) -/

section Introduction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 1.2, paper.tex 293. A star cutset of the subgraph induced by `J`: a set of vertices
whose deletion leaves at least two components and which contains a vertex adjacent to all its
other vertices. -/
def IsStarCutset (J C : Finset V) : Prop :=
  C ⊆ J ∧ (∃ D₁ D₂, Piece G (J \ C) D₁ ∧ Piece G (J \ C) D₂ ∧ D₁ ≠ D₂) ∧
    ∃ c ∈ C, ∀ u ∈ C, u ≠ c → G.Adj c u

/-- Sec. 1.2, paper.tex 299. A cap of the subgraph induced by `J`: a hole `p 0, …, p (n-1)` and
a vertex `c` of `J` outside it whose only neighbors on the hole are two consecutive
vertices. -/
def IsCap (J : Finset V) (p : ℕ → V) (n : ℕ) (c : V) : Prop :=
  Rim G J p n ∧ c ∈ J ∧ (∀ i < n, c ≠ p i) ∧
    ∃ u w, u ≠ w ∧ rimNeighbors G p n c = {u, w} ∧ G.Adj u w

/-- Sec. 1.2, paper.tex 315. The subgraph induced by `J` has a tree decomposition in which
every bag has independence number at most `k`. -/
def HasBagBound (J : Finset V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (D : TreeDecomposition G J ι), ∀ t, alpha G (D.bag t) ≤ k

/-- Sec. 1.2, paper.tex 315. The tree-independence number of the subgraph induced by `J`: the
minimum, over its tree decompositions, of the largest independence number of a bag. (The
value 0 in the second branch is never used: the decomposition with one bag always exists.) -/
def treeIndependenceNumber (J : Finset V) : ℕ := by
  classical
  exact if h : ∃ k, HasBagBound G J k then Nat.find h else 0

/-- Sec. 1, paper.tex 249. The weight of a vertex set for vertex weights `w` in an additive
commutative monoid. -/
def weightOf {M : Type*} [AddCommMonoid M] (w : V → M) (I : Finset V) : M := ∑ x ∈ I, w x

/-- Sec. 1, paper.tex 249. The largest weight of an independent set of the subgraph induced by
`S`, for vertex weights in a linearly ordered additive commutative monoid: the optimum of the
weighted problem. -/
def maxWeight {M : Type*} [AddCommMonoid M] [LinearOrder M] (w : V → M) (S : Finset V) : M :=
  (independentFamily G S).sup'
    ⟨∅, (mem_independentFamily G S ∅).mpr ⟨Finset.empty_subset S, independent_empty G⟩⟩
    (weightOf w)

end Introduction

/-! ## Checks -/

section Checks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A hole has at least four vertices. -/
theorem hole_four_le {J : Finset V} {p : ℕ → V} {n : ℕ} (hole : IsHole G J p n) : 4 ≤ n :=
  hole.long

/-- A hole of an induced subgraph is a hole of every larger induced subgraph. -/
theorem hole_mono {W J : Finset V} {p : ℕ → V} {n : ℕ} (sub : W ⊆ J) (hole : IsHole G W p n) :
    IsHole G J p n :=
  ⟨hole.long, fun i hi => sub (hole.inside i hi), hole.pair⟩

/-- paper.tex 641-647: an induced subgraph of a hub-free induced subgraph is hub-free. -/
theorem hubFree_mono {W J : Finset V} (sub : W ⊆ J) (free : HubFree G J) : HubFree G W := by
  intro v hv hub
  apply free v (sub hv)
  rcases hub with ⟨p, n, ⟨hole, cw, off, three⟩, noPath, noEdge⟩ | loaded
  · exact Or.inl ⟨p, n, ⟨hole_mono G sub hole, sub cw, off, three⟩, noPath, noEdge⟩
  · exact Or.inr (EHFHub.LoadedCorner.mono sub loaded)

/-- The definition of even-hole-free graphs through holes agrees with
`EHFInterfaces.EvenHoleFree`. -/
theorem evenHoleFree_iff : EvenHoleFree G ↔ EvenHoleFreeOn G Finset.univ := by
  constructor
  · intro ehf p n hole even
    apply ehf n hole.long even
    refine ⟨fun i => p i.val, ?_, ?_⟩
    · intro i j same
      by_contra diff
      exact hole.distinct i.isLt j.isLt (fun e => diff (Fin.ext e)) same
    · intro i j
      have hi := i.isLt
      have hj := j.isLt
      refine (hole.adj i.isLt j.isLt).trans ?_
      rw [cycleConsecutive_iff]
      constructor <;> (intro h; omega)
  · intro free n long even ⟨f, inj, adj⟩
    have pos : 0 < n := by omega
    let p : ℕ → V := fun k => if hk : k < n then f ⟨k, hk⟩ else f ⟨0, pos⟩
    have val (k : ℕ) (hk : k < n) : p k = f ⟨k, hk⟩ := dif_pos hk
    apply free p n ?_ even
    refine ⟨long, fun i _ => Finset.mem_univ _, ?_⟩
    intro i j lt hj
    have hi : i < n := by omega
    rw [val i hi, val j hj]
    constructor
    · intro same
      have e : i = j := congrArg Fin.val (inj same)
      omega
    · rw [adj, cycleConsecutive_iff]
      show (i + 1 = j ∨ j + 1 = i ∨ (i + 1 = n ∧ j = 0) ∨ (j + 1 = n ∧ i = 0)) ↔
        (i + 1 = j ∨ i = 0 ∧ j + 1 = n)
      constructor <;> (intro h; omega)

/-- Eq. (2), paper.tex 940-943: the value of `K`. -/
theorem paperK_eq : paperK = 23 * (cFun 29 + cFun 2) := by decide

/-- Eq. (2), paper.tex 940-943: the value of `L`. -/
theorem paperL_eq : paperL = 3 * paperK + 1 := by decide

end Checks

end

end EHFPaper
