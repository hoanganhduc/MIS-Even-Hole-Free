import Statements.PaperDefs

/-!
# The statements of Sections 1-5 and the remark on vertex weights in Section 7

One `Prop` for every numbered statement, example, remark and in-text mathematical claim of Sections
1-5 of `paper.tex` and of paper.tex 3652-3653, in namespace `EHFPaper.Statement`; cited results that
the proofs use are in `EHFPaper.Cited`. No statement is proved in this file. Conventions:

* a statement about "a graph" quantifies over all finite graphs `G` on a type `V`;
* where the paper speaks of an even-hole-free graph `J` that the algorithm meets as an induced
  subgraph, the statement assumes `EvenHoleFree G` for the whole graph and is stated for every
  vertex set `J`; the case `J = univ` is the sentence of the paper;
* running-time parts are not stated here; they are in module `CostStatements`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## The two example graphs -/

/-- Example 3.1, paper.tex 885: `i j` is an edge of the nine-cycle `0, …, 8` in this direction,
or `i = 9` and `j ∈ {0, 3, 6}`. -/
def exampleRel (i j : Fin 10) : Prop :=
  (i.val < 9 ∧ j.val < 9 ∧ (i.val + 1) % 9 = j.val) ∨ (i.val = 9 ∧ j.val < 9 ∧ j.val % 3 = 0)

instance (i j : Fin 10) : Decidable (exampleRel i j) := by
  unfold exampleRel
  infer_instance

/-- Example 3.1, paper.tex 885: the nine-cycle on `0, …, 8` and the vertex `9` adjacent
precisely to `0, 3, 6`. -/
def exampleGraph : SimpleGraph (Fin 10) := SimpleGraph.fromRel exampleRel

instance : DecidableRel exampleGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (exampleRel a b ∨ exampleRel b a)))

/-- paper.tex 1215: the edges `xr, rd, rp, pq` with `x = 0, r = 1, d = 2, p = 3, q = 4`. -/
def treeRel (i j : Fin 5) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) ∨
    (i.val = 3 ∧ j.val = 4)

instance (i j : Fin 5) : Decidable (treeRel i j) := by
  unfold treeRel
  infer_instance

/-- paper.tex 1215: the tree with edges `xr, rd, rp, pq`. -/
def treeGraph : SimpleGraph (Fin 5) := SimpleGraph.fromRel treeRel

instance : DecidableRel treeGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (treeRel a b ∨ treeRel b a)))

/-- An induced pair of disjoint edges `ab`, `cd` in the subgraph induced by `Y` (paper.tex 1494). -/
def HasInducedTwoEdges {V : Type*} (G : SimpleGraph V) (Y : Finset V) : Prop :=
  ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y, G.Adj a b ∧ G.Adj c d ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d

/-- `ord` lists the vertices of `U`, each once (paper.tex 999). -/
def IsOrdering {V : Type*} [DecidableEq V] (U : Finset V) (ord : List V) : Prop :=
  ord.Nodup ∧ ord.toFinset = U

/-- Theorem 4.10 and Remark 3.2, paper.tex 1548 and 1040: for every `i ∈ {0, …, s}`, every
component `C` of `H - {v_1, …, v_i}` satisfies `α_H(N_H(C)) ≤ b`, where `H = G[U]` and
`ord = v_1, …, v_s`. -/
def PrefixBound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (b : ℕ) : Prop :=
  ∀ i ≤ ord.length, ∀ C, Piece G (U \ (ord.take i).toFinset) C → alpha G (rim G U C) ≤ b

/-- Lemmas 4.8-4.9, paper.tex 1504 and 1514: `Z` is the union of at most `k` members of `𝒞(J)`. -/
def IsCliqueUnion {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : Finset V) (k : ℕ) (Z : Finset V) : Prop :=
  ∃ T : Finset (Finset V), T ⊆ cliqueFamily G J ∧ T.card ≤ k ∧ Z = T.biUnion id

/-- Lemma 4.7, paper.tex 1487: at most `k` members of `𝒞(J)` cover `Y`. -/
def CoveredByCliques {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : Finset V) (k : ℕ) (Y : Finset V) : Prop :=
  ∃ T : Finset (Finset V), T ⊆ cliqueFamily G J ∧ T.card ≤ k ∧ Y ⊆ T.biUnion id

/-- Sec. 3.1, paper.tex 835-847. One round of the main loop on the current vertex set `S`: the
premises of the two deletion rules of `MainLoop`, without the rest of the run. -/
inductive Step {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V → Finset V → Prop
  | deleteFirst {S : Finset V} {x r : V} {ord : List V}
      (pair : IsChosenPair G S x r) (order : ProcedureOrder G (unionIn G S x r) ord)
      (yes : tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r)) :
      Step G S (S.erase x)
  | deleteSecond {S : Finset V} {x r : V} {ord : List V}
      (pair : IsChosenPair G S x r) (order : ProcedureOrder G (unionIn G S x r) ord)
      (no : ¬ tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r)) :
      Step G S (S.erase r)

/-- Sec. 3.2, paper.tex 979-985. One round of the ordering procedure: from the list `q` of pairs
it appends the vertex `v` and leaves the list `q'`. The two rules are those of `OrderRun`. -/
inductive OrderStep {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    List (Finset V × Finset V) → V → List (Finset V × Finset V) → Prop
  | keep {C T : Finset V} {rest : List (Finset V × Finset V)} (meet : (C ∩ T).Nonempty) :
      OrderStep G U ((C, T) :: rest) ((C ∩ T).min' meet)
        (queueWith (scanPieces G (C.erase ((C ∩ T).min' meet))) T ++ rest)
  | fresh {C T T' : Finset V} {rest : List (Finset V × Finset V)}
      (miss : C ∩ T = ∅) (found : chooseBlock G U C = some T') (meet : (C ∩ T').Nonempty) :
      OrderStep G U ((C, T) :: rest) ((C ∩ T').min' meet)
        (queueWith (scanPieces G (C.erase ((C ∩ T').min' meet))) T' ++ rest)

/-- Sec. 3.2, paper.tex 975-985. The list `q` of pairs occurs during the ordering procedure on
`H = G[U]`. -/
def QueueReachable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (q : List (Finset V × Finset V)) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ v, OrderStep G U a v b) (queueWith (scanPieces G U) ∅) q

/-- Sec. 3.2 and paper.tex 1766. `OrderRun` with the number `s` of searches made: a round that
keeps its set `T` makes none, a round that chooses a new set makes one. -/
inductive OrderRunSearches {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    List (Finset V × Finset V) → List V → ℕ → Prop
  | done : OrderRunSearches G U [] [] 0
  | keep {C T : Finset V} {rest : List (Finset V × Finset V)} {out : List V} {s : ℕ}
      (meet : (C ∩ T).Nonempty)
      (run : OrderRunSearches G U
        (queueWith (scanPieces G (C.erase ((C ∩ T).min' meet))) T ++ rest) out s) :
      OrderRunSearches G U ((C, T) :: rest) ((C ∩ T).min' meet :: out) s
  | fresh {C T T' : Finset V} {rest : List (Finset V × Finset V)} {out : List V} {s : ℕ}
      (miss : C ∩ T = ∅) (found : chooseBlock G U C = some T')
      (meet : (C ∩ T').Nonempty)
      (run : OrderRunSearches G U
        (queueWith (scanPieces G (C.erase ((C ∩ T').min' meet))) T' ++ rest) out s) :
      OrderRunSearches G U ((C, T) :: rest) ((C ∩ T').min' meet :: out) (s + 1)

/-- paper.tex 3652-3653. The largest weight of an independent set of the subgraph induced by
`S`, for vertex weights `w`. -/
def weightedAlpha {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ)
    (S : Finset V) : ℕ :=
  (independentFamily G S).sup (weight w)

/-! ## Cited results -/

namespace Cited

/-- Observation cited in the proof of Lemma 4.3, paper.tex 1302: an even-hole-free graph
contains no theta, no near-prism and no even wheel. -/
def chudnovskySeymour : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G →
      ¬ HasTheta G Finset.univ ∧ ¬ HasNearPrism G Finset.univ ∧ ¬ HasEvenWheel G Finset.univ

/-- Proper wheel theorem, paper.tex 1315-1317, for even-hole-free graphs: if `G` is
even-hole-free and `v` is the center of a proper wheel with rim `p`, then no component `D` of
`G - N[v]` has the whole rim inside `N[D]`. The paper uses only this case (Lemma 4.4); the cited
result holds for a larger class, which is not stated here. A wheel whose center sees the whole
rim is proper when it has at least four rim neighbors, as in the paper. -/
def properWheel : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (p : ℕ → V) (n : ℕ) (v : V), IsProperWheel G Finset.univ p n v →
      ∀ D, Piece G (exterior G v) D → ¬ (∀ i < n, p i ∈ closedSetNbhd G D)

/-- Coloring theorem cited in the proof of Lemma 4.7, paper.tex 1494: if the subgraph induced by
`Y` has no induced pair of disjoint edges and no clique of size `t + 1`, then `Y` is the union
of at most `binom(t+1, 2)` independent sets. Stated for an induced subgraph; `Y = univ` is the
cited sentence. -/
def wagon : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (t : ℕ),
    ¬ HasInducedTwoEdges G Y → (∀ C, C ⊆ Y → IsComplete G C → C.card ≤ t) →
      ∃ F : Finset (Finset V), F.card ≤ Nat.choose (t + 1) 2 ∧
        (∀ I ∈ F, I ⊆ Y ∧ Independent G I) ∧ Y ⊆ F.biUnion id

/-- paper.tex 918: in a graph with no induced four-cycle the number of maximal cliques is at
most quadratic in the order. "Quadratic" is read as a bound `c (s+1)^2` with an absolute
constant `c`. Not used in a proof of the paper. -/
def farber : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), NoInducedFourCycle G J →
      ∀ F : Finset (Finset V), (∀ C ∈ F, IsMaximalClique G J C) → F.card ≤ c * (J.card + 1) ^ 2

end Cited

namespace Statement

/-! ## Section 1 -/

/-- Theorem 1.1, paper.tex 277-280, functional part: on every even-hole-free graph, with any
order of the vertices as labels, the algorithm of Section 3 has a run, and every run returns a
maximum independent set. The polynomial time bound is in `CostStatements`. -/
def mainTheorem : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G →
      (∃ k I, AlgorithmReturns G k I) ∧
        ∀ k I, AlgorithmReturns G k I → IsMaximumIndependent G Finset.univ I

/-- paper.tex 254: every chordal graph is even-hole-free. -/
def chordalEvenHoleFree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ChordalOn G Finset.univ → EvenHoleFree G

/-- paper.tex 257: an odd cycle of length at least five (the whole graph is the cycle
`p 0, …, p (n-1)`) is even-hole-free and is not chordal. -/
def oddCycle : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ → V) (n : ℕ), Rim G Finset.univ p n → (∀ v, ∃ i < n, p i = v) → Odd n → 5 ≤ n →
      EvenHoleFree G ∧ ¬ ChordalOn G Finset.univ

/-- paper.tex 307: in an even-hole-free graph the union of two independent sets induces a
forest. -/
def unionIndependentForest : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ I J : Finset V, Independent G I → Independent G J →
      (G.induce ((↑(I ∪ J) : Set V))).IsAcyclic

/-- paper.tex 350: in a star with center `x` and at least two leaves, deleting `x` keeps the
independence number and deleting a leaf decreases it. -/
def starExample : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
    (∀ v, v ≠ x → G.Adj x v) → (∀ u v, u ≠ x → v ≠ x → ¬ G.Adj u v) → 3 ≤ Fintype.card V →
      alpha G (Finset.univ.erase x) = alpha G Finset.univ ∧
        ∀ l, l ≠ x → alpha G (Finset.univ.erase l) < alpha G Finset.univ

/-- paper.tex 441: in an even-hole-free graph, an induced path joining two nonadjacent
neighbors of `x` with interior outside `N[x]` has odd length. -/
def pathParity : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (x a b : V), G.Adj x a → G.Adj x b → a ≠ b → ¬ G.Adj a b →
      ∀ P : Route G Finset.univ a b, (∀ i, 0 < i → i < P.n → P.p i ∈ exterior G x) → Odd P.n

/-- paper.tex 504 and 1526-1528: if `B ⊆ J` and `α(B) ≤ 2K+1`, the connected sets `Y` of
`G[J]` with `α(Y ∩ B) > K` form a bramble. `Heavy` is OrderedGoal 3330. -/
def heavyBramble : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J B : Finset V), B ⊆ J → alpha G B ≤ 2 * paperK + 1 → Bramble G J (Heavy G J B paperK)

/-- paper.tex 508 and 1530: a subset of `J` meets every member of that bramble exactly when it
is a balanced separator for `B`. -/
def heavyHitIffBalanced : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J B Z : Finset V), B ⊆ J → Z ⊆ J →
      (Hits (Heavy G J B paperK) Z ↔ IsBalancedSeparator G J B Z)

/-- paper.tex 521: an even-hole-free graph has no induced cycle of length four. -/
def noFourCycle : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ J, NoInducedFourCycle G J

/-! ## Section 2 -/

/-- paper.tex 588: `α_G(∅) = 0`. -/
def alphaEmpty : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    alpha G (∅ : Finset V) = 0

/-- paper.tex 600: every induced subgraph of an even-hole-free graph is even-hole-free. -/
def inducedEvenHoleFree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ W J : Finset V, W ⊆ J → EvenHoleFreeOn G J → EvenHoleFreeOn G W) ∧
      ∀ S : Set V, EvenHoleFree G → EvenHoleFree (G.induce S)

/-- paper.tex 641: a vertex that is a hub in an induced subgraph is a hub in every larger
induced subgraph. -/
def hubInduced : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W J : Finset V) (v : V), W ⊆ J → IsHub G W v → IsHub G J v

/-- paper.tex 647: every induced subgraph of a hub-free graph is hub-free. -/
def hubFreeInduced : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W J : Finset V), W ⊆ J → HubFree G J → HubFree G W

/-- paper.tex 774: every atom is connected. -/
def atomConnected : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V), IsAtom G A → Joined G A

/-! ## Section 3 -/

/-- paper.tex 831: every vertex outside `U(x,r)` with a neighbor in `U(x,r)` is adjacent to
`x`. Stated for the current graph `G[S]` of the main loop; `S = univ` gives the set of Eq. (1). -/
def unionBoundary : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x r : V), x ∈ S → r ∈ S → G.Adj x r →
      (∀ w ∈ S, w ∉ unionIn G S x r → (∃ u ∈ unionIn G S x r, G.Adj u w) → G.Adj x w) ∧
        unionIn G Finset.univ x r = touched G x r

/-- paper.tex 853: the empty graph has a maximum independent set avoiding `A`. -/
def emptyUnion : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V), HasMaximumAvoiding G ∅ A

/-- Example 3.1, paper.tex 888: the graph is even-hole-free. -/
def exampleEvenHoleFree : Prop := EvenHoleFree exampleGraph

/-- Example 3.1, paper.tex 892: for each `x` on the nine-cycle, `G - N[x]` is connected, has six
or seven vertices and contains a neighbor of every vertex of `N(x)`. -/
def exampleCycleVertices : Prop :=
  ∀ x : Fin 10, x ≠ 9 →
    Joined exampleGraph (exterior exampleGraph x) ∧
      ((exterior exampleGraph x).card = 6 ∨ (exterior exampleGraph x).card = 7) ∧
      ∀ w, exampleGraph.Adj x w → ∃ t ∈ exterior exampleGraph x, exampleGraph.Adj w t

/-- Example 3.1, paper.tex 895: `G - N[9]` consists of the three disjoint edges `12`, `45`,
`78`, and each neighbor of `9` has neighbors in exactly two of them. -/
def exampleCenter : Prop :=
  exterior exampleGraph 9 = {1, 2, 4, 5, 7, 8} ∧
    Piece exampleGraph (exterior exampleGraph 9) {1, 2} ∧
    Piece exampleGraph (exterior exampleGraph 9) {4, 5} ∧
    Piece exampleGraph (exterior exampleGraph 9) {7, 8} ∧
    exampleGraph.Adj 1 2 ∧ exampleGraph.Adj 4 5 ∧ exampleGraph.Adj 7 8 ∧
    ∀ w, exampleGraph.Adj 9 w →
      let sees : Finset (Fin 10) → Prop := fun D => ∃ t ∈ D, exampleGraph.Adj w t
      (sees {1, 2} ∧ sees {4, 5} ∧ ¬ sees {7, 8}) ∨ (sees {1, 2} ∧ ¬ sees {4, 5} ∧ sees {7, 8}) ∨
        (¬ sees {1, 2} ∧ sees {4, 5} ∧ sees {7, 8})

/-- Example 3.1, paper.tex 899: with the labels `0, …, 9` the algorithm chooses the pair
`(9, 0)`, and `U(9,0) = {1, 2, 7, 8}`. -/
def exampleChoice : Prop :=
  IsChosenPair exampleGraph Finset.univ 9 0 ∧
    unionIn exampleGraph Finset.univ 9 0 = {1, 2, 7, 8} ∧
    touched exampleGraph 9 0 = {1, 2, 7, 8}

/-- Example 3.1, paper.tex 902-904: `{1, 8}` and `{2, 7}` are maximum independent sets of the
union, and `{2, 7}` avoids `N(0)`. -/
def exampleSets : Prop :=
  IsMaximumIndependent exampleGraph {1, 2, 7, 8} {1, 8} ∧
    IsMaximumIndependent exampleGraph {1, 2, 7, 8} {2, 7} ∧
    Disjoint ({2, 7} : Finset (Fin 10)) (nbhd exampleGraph 0)

/-- Example 3.1, paper.tex 899-904: some ordering of the union `{1, 2, 7, 8}` is produced by the
procedure, and for it the dynamic program answers yes with `A = {1, 2, 7, 8} ∩ N(0)`. This is
the case in which the round deletes `9`; the deletion and its uniqueness are `exampleStep`. -/
def exampleDeletion : Prop :=
  ∃ ord : List (Fin 10), ProcedureOrder exampleGraph {1, 2, 7, 8} ord ∧
    tableAnswer exampleGraph {1, 2, 7, 8} ord ({1, 2, 7, 8} ∩ nbhd exampleGraph 0)

/-- paper.tex 464-465: the graph of Example 3.1 is not hub-free: `9` is the center of a proper
wheel. -/
def exampleHub : Prop :=
  IsProperWheelCenter exampleGraph Finset.univ 9 ∧ ¬ HubFree exampleGraph Finset.univ

/-- paper.tex 939-942: `K = 23 (c(29) + c(2)) = 10074` and `L = 3K + 1 = 30223`. -/
def constants : Prop :=
  paperK = 23 * (cFun 29 + cFun 2) ∧ paperK = 10074 ∧ paperL = 3 * paperK + 1 ∧ paperL = 30223

/-- paper.tex 970: if `H[D ∪ N_H(D)]` has no induced four-cycle and the search chooses the new
set `T` in a nonempty set `D ⊆ U`, then `T` is a nonempty subset of `D` and `α_H(T) ≤ K`. The
first hypothesis is the standing assumption of the construction of `𝒞` (paper.tex 925); without
it the bound fails: if `D` is one side, of size `K+1`, of a complete bipartite graph whose other
side `N_H(D)` has size `2K+1` and smaller labels, rule (2) adds sets containing all of `D`, every
union passing the search contains `D`, and so `T = D` and `α_H(T) = K+1`. -/
def chosenBlockSmall : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U D T : Finset V), D ⊆ U → D.Nonempty → NoInducedFourCycle G (D ∪ rim G U D) →
      chooseBlock G U D = some T → T ⊆ D ∧ T.Nonempty ∧ alpha G T ≤ paperK

/-- paper.tex 1001 and 1005-1020, with Eq. (4): for every ordering of the vertices of `H = G[U]`
and every vertex `v`: all vertices of `B_v` precede `v`; for a child `u` of `v`, the set `D_u`
is a component of `H[D_v \ {v}]` and `B_u ⊆ B_v ∪ {v}`; `D_v \ {v}` is the union of the sets
`D_u` over the children, which are pairwise disjoint and anticomplete. -/
def childrenPartition : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ v ∈ U,
      Disjoint (boundarySet G U ord v) (laterSet ord v) ∧
      (∀ u ∈ children G ord v,
        Piece G ((subtreeSet G ord v).erase v) (subtreeSet G ord u) ∧
          boundarySet G U ord u ⊆ insert v (boundarySet G U ord v)) ∧
      (subtreeSet G ord v).erase v = (children G ord v).biUnion (subtreeSet G ord) ∧
      ∀ u ∈ children G ord v, ∀ w ∈ children G ord v, u ≠ w →
        Disjoint (subtreeSet G ord u) (subtreeSet G ord w) ∧
          Anticomplete G (subtreeSet G ord u) (subtreeSet G ord w)

/-- paper.tex 1005 and 1020-1021: every vertex that is not a root has exactly one parent, and
every parent precedes its children. -/
def uniqueParent : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord →
      (∀ u ∈ U, u ∉ roots G U ord → ∃! v, v ∈ U ∧ u ∈ children G ord v) ∧
      (∀ u ∈ U, u ∈ roots G U ord → ∀ v ∈ U, u ∉ children G ord v) ∧
      ∀ v ∈ U, ∀ u ∈ children G ord v, u ≠ v ∧ u ∈ laterSet ord v

/-- Remark 3.2, paper.tex 1029-1037: for every ordering of the vertices of a nonempty `H = G[U]`
there is a tree decomposition of `H` on the vertices of `H` whose tree consists of the forest
edges and of edges between roots, and whose bag at `v` is `B_v ∪ {v}`. -/
def remarkTreeDecomposition : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), U.Nonempty → IsOrdering U ord →
      ∃ D : TreeDecomposition G U {v : V // v ∈ U},
        (∀ t, D.bag t = insert t.val (boundarySet G U ord t.val)) ∧
        (∀ s t : {v : V // v ∈ U}, t.val ∈ children G ord s.val → D.tree.Adj s t) ∧
        ∀ s t : {v : V // v ∈ U}, D.tree.Adj s t →
          t.val ∈ children G ord s.val ∨ s.val ∈ children G ord t.val ∨
            (s.val ∈ roots G U ord ∧ t.val ∈ roots G U ord)

/-- Remark 3.2, paper.tex 1031: each edge of `H` occurs in the bag of its later endpoint. -/
def remarkLaterEndpoint : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord →
      ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → v ∈ laterSet ord u → u ∈ boundarySet G U ord v

/-- Remark 3.2, paper.tex 1040: for the ordering that the procedure constructs on a hub-free
even-hole-free graph, every bag `B_v ∪ {v}` has independence number at most `L + 1`. -/
def remarkBags : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (U : Finset V) (ord : List V), HubFree G U → ProcedureOrder G U ord →
      ∀ v ∈ U, alpha G (insert v (boundarySet G U ord v)) ≤ paperL + 1

/-- Remark 3.2, paper.tex 1044: some maximum independent set of `H` avoids `A` if and only if
`α(H - A) = α(H)`. -/
def avoidIff : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V), HasMaximumAvoiding G U A ↔ alpha G (U \ A) = alpha G U

/-- paper.tex 1082-1084: at a leaf `v` of the forest, `D_v = {v}`; if `v ∈ P` the empty set is the
maximum independent set of `H[D_v \ P]` and avoids `A`; otherwise the only one is `{v}`, which
avoids `A` exactly when `v ∉ A`. -/
def leafTable : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ v ∈ U, children G ord v = ∅ →
      subtreeSet G ord v = {v} ∧
      ∀ P A : Finset V,
        (v ∈ P → tableValue G ord v P = 0 ∧ HasMaximumAvoiding G (subtreeSet G ord v \ P) A) ∧
        (v ∉ P → tableValue G ord v P = 1 ∧
          (∀ I, IsMaximumIndependent G (subtreeSet G ord v \ P) I ↔ I = {v}) ∧
          (HasMaximumAvoiding G (subtreeSet G ord v \ P) A ↔ v ∉ A))

/-! ## Section 4 -/

/-- paper.tex 1100: for adjacent `x`, `r`, `U(x,r) = ∅` if and only if `N[r] ⊆ N[x]`. -/
def emptyUnionIff : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x r : V),
    G.Adj x r → (touched G x r = ∅ ↔ closedNbhd G r ⊆ closedNbhd G x)

/-- paper.tex 1103: if `N[r] ⊆ N[x]`, replacing `x` by `r` in an independent set containing `x`
gives an independent set. -/
def replaceEndpoint : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x r : V),
    G.Adj x r → closedNbhd G r ⊆ closedNbhd G x →
      ∀ I : Finset V, Independent G I → x ∈ I →
        Independent G (insert r (I.erase x)) ∧ (insert r (I.erase x)).card = I.card

/-- Lemma 4.1 (lem:safe), paper.tex 1110-1116: for adjacent `x`, `r` of an even-hole-free graph
and `U = U(x,r)`: (1) if `α(U \ N(r)) = α(U)` then `α(G - x) = α(G)`; (2) if
`α(U \ N(r)) < α(U)` then `α(G - r) = α(G)`. -/
def safe : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ x r : V, G.Adj x r →
      (alpha G (touched G x r \ nbhd G r) = alpha G (touched G x r) →
        alpha G (Finset.univ.erase x) = alpha G Finset.univ) ∧
      (alpha G (touched G x r \ nbhd G r) < alpha G (touched G x r) →
        alpha G (Finset.univ.erase r) = alpha G Finset.univ)

/-- paper.tex 1214-1217: in the tree with edges `xr, rd, rp, pq`, the components of `G - N[x]`
are `{p, q}` and `{d}`; the first has a maximum independent set avoiding `N(r)`, the second has
none; `α(G) = 3` and `α(G - x) = 2`. -/
def treeExample : Prop :=
  exterior treeGraph 0 = {2, 3, 4} ∧
    Piece treeGraph (exterior treeGraph 0) {3, 4} ∧ Piece treeGraph (exterior treeGraph 0) {2} ∧
    HasMaximumAvoiding treeGraph {3, 4} (nbhd treeGraph 1) ∧
    ¬ HasMaximumAvoiding treeGraph {2} (nbhd treeGraph 1) ∧
    alpha treeGraph Finset.univ = 3 ∧ alpha treeGraph (Finset.univ.erase 0) = 2

/-- paper.tex 1224-1225: the two forms of "covered" agree. -/
def coveredEquiv : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (v : V), CoveredIn G J v ↔ Covered G J v

/-- Lemma 4.2 (lem:host), paper.tex 1235-1237: if `G` is even-hole-free and `U = U(x,r)` is
inclusion-minimal among these sets over all ordered pairs of adjacent vertices, then every
vertex of `U` is covered in `G[U ∪ N(U) ∪ {x}]`. -/
def host : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ x r : V, G.Adj x r → MinimalUnion G (touched G x r) →
      ∀ y ∈ touched G x r, CoveredIn G (EHFMinimumEdge.host G x (touched G x r)) y

/-- Lemma 4.3 (lem:wheel-parity), part (a), paper.tex 1288-1296: an even-hole-free graph
contains neither a theta nor a near-prism. -/
def wheelParityA : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ¬ HasTheta G Finset.univ ∧ ¬ HasNearPrism G Finset.univ

/-- Lemma 4.3 (lem:wheel-parity), part (b), paper.tex 1288-1296: in an even-hole-free graph, a
vertex outside a hole with a positive even number of neighbors on the hole has exactly two
such neighbors, and they are adjacent. -/
def wheelParityB : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (p : ℕ → V) (n : ℕ) (x : V), Rim G Finset.univ p n →
      (∀ i < n, x ≠ p i) → 0 < (rimNeighbors G p n x).card →
      Even (rimNeighbors G p n x).card →
        ∃ u w, u ≠ w ∧ rimNeighbors G p n x = {u, w} ∧ G.Adj u w

/-- Lemma 4.4 (lem:wheel), paper.tex 1322-1324: a vertex covered in an even-hole-free graph is
not the center of a proper wheel. For `J = univ` this is the sentence of the paper. -/
def wheel : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (J : Finset V) (v : V), CoveredIn G J v → ¬ IsProperWheelCenter G J v

/-- Lemma 4.5 (lem:nohub), first sentence, paper.tex 1336-1338: a vertex covered in an
even-hole-free graph is not a hub. For `J = univ` this is the sentence of the paper. -/
def noHub : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (J : Finset V) (v : V), CoveredIn G J v → ¬ IsHub G J v

/-- Lemma 4.5 (lem:nohub), second sentence, paper.tex 1341: if every vertex of `U` is covered
in an even-hole-free graph, then `G[U]` is hub-free. For `J = univ` this is the sentence of the
paper. -/
def noHubSubset : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (J U : Finset V), U ⊆ J → (∀ v ∈ U, CoveredIn G J v) → HubFree G U

/-- paper.tex 1443 and 462: for a pair chosen with `U(x,r)` inclusion-minimal in an
even-hole-free graph, `G[U(x,r)]` is hub-free. -/
def chosenHubFree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ x r : V, G.Adj x r → MinimalUnion G (touched G x r) →
      HubFree G (touched G x r)

/-- Lemma 4.6 (lem:pool), paper.tex 1456-1458: if `J` has `s` vertices and no induced
four-cycle, then `𝒞(J)` consists of at most `1 + s(s+1)/2` cliques of `J` and contains every
maximal clique of `J`. -/
def pool : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), NoInducedFourCycle G J →
      (∀ C ∈ cliqueFamily G J, C ⊆ J ∧ IsComplete G C) ∧
      (cliqueFamily G J).card ≤ 1 + J.card * (J.card + 1) / 2 ∧
      ∀ C, IsMaximalClique G J C → C ∈ cliqueFamily G J

/-- Lemma 4.7 (lem:cliquecover), paper.tex 1485-1488: if `J` has no induced four-cycle and
`Y ⊆ V(J)` has `α_J(Y) ≤ t`, then at most `c(t)` members of `𝒞(J)` cover `Y`. -/
def cliqueCover : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), NoInducedFourCycle G J → ∀ (t : ℕ) (Y : Finset V), Y ⊆ J →
      alpha G Y ≤ t → CoveredByCliques G J (cFun t) Y

/-- Lemma 4.8 (lem:globalhit), paper.tex 1503-1505: in a hub-free even-hole-free graph `J`,
every bramble is hit by the union of at most `K` members of `𝒞(J)`. -/
def globalHit : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ J : Finset V, HubFree G J → ∀ F : Finset V → Prop, Bramble G J F →
      ∃ Z, IsCliqueUnion G J paperK Z ∧ Hits F Z

/-- Lemma 4.9 (lem:balanced), paper.tex 1513-1516, functional part: if `J` is hub-free and
even-hole-free and `B ⊆ V(J)` has `α_J(B) ≤ 2K+1`, the search returns a union `Z` of at most
`K` members of `𝒞(J)` that satisfies Eq. (3), and `α_J(Z) ≤ K`. The time part is in
`CostStatements`. -/
def balanced : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ J B : Finset V, HubFree G J → B ⊆ J → alpha G B ≤ 2 * paperK + 1 →
      ∃ Z, search G J B = some Z ∧ IsCliqueUnion G J paperK Z ∧
        IsBalancedSeparator G J B Z ∧ alpha G Z ≤ paperK

/-- Theorem 4.10 (thm:order), paper.tex 1546-1551, functional part: on a hub-free
even-hole-free graph `H = G[U]` the procedure of Sec. 3.2 has a run; every run orders all
vertices of `H`, each once, and for the resulting ordering `v_1, …, v_s` and every
`i ∈ {0, …, s}`, every component `C` of `H - {v_1, …, v_i}` satisfies `α_H(N_H(C)) ≤ L`. The
time part is in `CostStatements`. -/
def order : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ U : Finset V, HubFree G U →
      (∃ ord, ProcedureOrder G U ord) ∧
      ∀ ord, ProcedureOrder G U ord →
        IsOrdering U ord ∧ PrefixBound G U ord paperL

/-- Lemma 4.11 (lem:projection), paper.tex 1599-1601: for each vertex `v` of `H`, the family
obtained at `v` is exactly `𝒫_v`. Stated for every ordering of the vertices of `H`. -/
def projectionLemma : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord →
      ∀ v ∈ U, ∀ P, Obtained G U ord v P ↔ P ∈ forbiddenFamily G U ord v

/-- Lemma 4.12 (lem:score), paper.tex 1624-1634: for `v ∈ V(H)` and `P ∈ 𝒫_v`: (a) `f_v(P)` is
the maximum over `E ⊆ {v} \ P` of `|E| + Σ_{u ∈ C_v} f_u(P_u(E))`; (b) `P ∈ 𝒬_v` if and only if
some `E` attaining the maximum satisfies `E ∩ A = ∅` and `P_u(E) ∈ 𝒬_u` for every child `u`.
Stated for every ordering of the vertices of `H` and every set `A`. -/
def score : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (A : Finset V), IsOrdering U ord →
      ∀ v ∈ U, ∀ P ∈ forbiddenFamily G U ord v,
        tableValue G ord v P = (({v} \ P).powerset).sup (choiceValue G U ord v P) ∧
        (InQ G U ord A v P ↔
          ∃ E, E ⊆ {v} \ P ∧ choiceValue G U ord v P E = tableValue G ord v P ∧
            Disjoint E A ∧ ∀ u ∈ children G ord v, InQ G U ord A u (projection G U ord u P E))

/-- paper.tex 1653: for each root `v`, `D_v` is a component of `H` and `𝒫_v = {∅}`. -/
def rootFamily : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ v ∈ roots G U ord,
      Piece G U (subtreeSet G ord v) ∧ forbiddenFamily G U ord v = {∅}

/-- Eq. (9), paper.tex 1659-1665: `α(H - A) = α(H)` if and only if `∅ ∈ 𝒬_v` for every root
`v`. -/
def result : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (A : Finset V), IsOrdering U ord →
      (alpha G (U \ A) = alpha G U ↔ ∀ v ∈ roots G U ord, InQ G U ord A v ∅)

/-- paper.tex 1696: the dynamic program computes `f_v` and `𝒬_v`: the table at `v` stores an
entry exactly for the sets `P ∈ 𝒫_v`, and this entry is `f_v(P)` with the flag true exactly
when `P ∈ 𝒬_v`; hence the answer is yes exactly when `α(H - A) = α(H)`. -/
def tablesCorrect : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (A : Finset V), IsOrdering U ord →
      (∀ v ∈ U, ∀ P,
        ((storedEntry G U ord A v P).isSome ↔ P ∈ forbiddenFamily G U ord v) ∧
        ∀ e, storedEntry G U ord A v P = some e →
          e.1 = tableValue G ord v P ∧ (e.2 = true ↔ InQ G U ord A v P)) ∧
      (tableAnswer G U ord A ↔ alpha G (U \ A) = alpha G U)

/-- Proposition 4.13 (prop:correct), paper.tex 1674-1680: for every `n`-vertex even-hole-free
graph, (a) the set returned by the algorithm is a maximum independent set, and (b) if `n ≥ 1`
the algorithm makes at most `n - 1` deletions. "The set returned" is read as: a run exists and
every run has these properties. -/
def correct : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G →
      (∃ k I, AlgorithmReturns G k I) ∧
      ∀ k I, AlgorithmReturns G k I →
        IsMaximumIndependent G Finset.univ I ∧ (1 ≤ Fintype.card V → k ≤ Fintype.card V - 1)

/-- paper.tex 1685: at the beginning of each iteration `α(G_0[S]) = α(G_0)`: every vertex set
reached from `V(G_0)` by rounds of the main loop has the independence number of `G_0`. -/
def loopInvariant : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ S : Finset V, Relation.ReflTransGen (Step G) Finset.univ S →
      alpha G S = alpha G Finset.univ

/-- paper.tex 1699-1701: each deletion preserves the independence number of the current
graph. -/
def stepPreserves : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ S S' : Finset V, Step G S S' → alpha G S' = alpha G S

/-- paper.tex 1704-1705: a run of the main loop from `S` is a sequence of rounds that ends with
an edgeless graph, and the set left is independent and has `α(G_0[S])` vertices. -/
def loopPostcondition : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (S I : Finset V) (k : ℕ), MainLoop G k S I →
      Relation.ReflTransGen (Step G) S I ∧ Independent G I ∧ I ⊆ S ∧ I.card = alpha G S

/-- paper.tex 344-346 and 1704: in a graph with an edge a round of the main loop is possible
(for an even-hole-free input), it deletes one vertex, and this vertex is an end of an edge. -/
def stepProgress : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ S : Finset V,
      ((∃ x ∈ S, ∃ r ∈ S, G.Adj x r) → ∃ S', Step G S S') ∧
      ∀ S', Step G S S' → ∃ z ∈ S, S' = S.erase z ∧ ∃ y ∈ S, G.Adj z y

/-! ## Section 5: counting claims (the operation counts are in `CostStatements`) -/

/-- paper.tex 1742: a graph on `n` vertices has at most `n(n-1)` ordered pairs of adjacent
vertices. -/
def pairCount : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ((Finset.univ : Finset (V × V)).filter (fun q => G.Adj q.1 q.2)).card ≤
      Fintype.card V * (Fintype.card V - 1)

/-- paper.tex 1776: at every stage of its construction, the family `𝒞(J)` of a graph `J` with
at most `n` vertices has at most `(n+1)^2` members. A stage is the family of a final segment of
the increasing list of the vertices of `J`. The bound needs no hypothesis on `J`. -/
def poolStages : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (n : ℕ), J.card ≤ n →
      ∀ i, (cliqueFamilyOfList G ((J.sort (· ≤ ·)).drop i)).card ≤ (n + 1) ^ 2

/-- paper.tex 1797: the search examines at most `(n+1)^{2K}` subfamilies (for every graph `J`
with at most `n` vertices). -/
def subfamilyCount : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (n : ℕ), J.card ≤ n →
      ((cliqueFamily G J).powersetCard (min paperK (cliqueFamily G J).card)).card ≤
        (n + 1) ^ (2 * paperK)

/-- paper.tex 1808-1811: a union `Z ⊆ V(J)` fails Eq. (3) if and only if some `(K+1)`-subset of
`B \ Z` is independent and lies in a single component of `J - Z`; there are at most `n^{K+1}`
such subsets when `J` has at most `n` vertices. -/
def balanceTest : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J B Z : Finset V) (n : ℕ), Z ⊆ J → B ⊆ J → J.card ≤ n →
      (¬ IsBalancedSeparator G J B Z ↔
        ∃ I ∈ (B \ Z).powersetCard (paperK + 1), Independent G I ∧
          ∃ R, Piece G (J \ Z) R ∧ I ⊆ R) ∧
      ((B \ Z).powersetCard (paperK + 1)).card ≤ n ^ (paperK + 1)

/-- Eq. (10), paper.tex 1844-1853, in a stronger form: for `H = G[U]`, if `α_H(B_v) ≤ L`, then
`|𝒫_v| ≤ Σ_{j=0}^{min(m,L)} binom(m,j) ≤ (m+1)^L` with `m = |U|`, which is at most the number
of vertices of the current graph `G` used in Eq. (10). The bound as printed is
`keyCountGlobal`. -/
def keyCount : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (v : V), alpha G (boundarySet G U ord v) ≤ paperL →
      ((forbiddenFamily G U ord v).card ≤
          (∑ j ∈ Finset.range (min U.card paperL + 1), Nat.choose U.card j)) ∧
        ((∑ j ∈ Finset.range (min U.card paperL + 1), Nat.choose U.card j) ≤
          (U.card + 1) ^ paperL)

/-- Eq. (10), paper.tex 1844-1853, with the number `n` of vertices of the whole graph in place
of `|U|`: if `α_H(B_v) ≤ L`, then `|𝒫_v| ≤ Σ_{j=0}^{min(n,L)} binom(n,j) ≤ (n+1)^L`. -/
def keyCountGlobal : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (v : V), alpha G (boundarySet G U ord v) ≤ paperL →
      ((forbiddenFamily G U ord v).card ≤
          (∑ j ∈ Finset.range (min (Fintype.card V) paperL + 1), Nat.choose (Fintype.card V) j)) ∧
        ((∑ j ∈ Finset.range (min (Fintype.card V) paperL + 1), Nat.choose (Fintype.card V) j) ≤
          (Fintype.card V + 1) ^ paperL)

/-- paper.tex 1742, for the current graph `G[S]`: it has at most `|S| (|S| - 1)` ordered pairs
of adjacent vertices. -/
def pairCountIn : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V),
    ((S ×ˢ S).filter (fun q => G.Adj q.1 q.2)).card ≤ S.card * (S.card - 1)

/-- paper.tex 1844: for `v = v_i`, the set `D_v` is a component of `H - {v_1, …, v_{i-1}}`. -/
def subtreeComponent : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ v ∈ U,
      laterSet ord v = U \ (ord.takeWhile (fun w => decide (w ≠ v))).toFinset ∧
        Piece G (laterSet ord v) (subtreeSet G ord v)

/-- Eq. (11), paper.tex 1844 and 1858-1861: for an even-hole-free graph `G`, a vertex set `U`
with `H = G[U]` hub-free and the ordering constructed on `H`, `α_H(B_v) ≤ L` for every vertex
`v` of `H`, and the sum of `|𝒫_v|` over `v ∈ V(H)` is at most `n(n+1)^L`, where `n` is the
number of vertices of `G`. -/
def archive : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (U : Finset V) (ord : List V), HubFree G U → ProcedureOrder G U ord →
      (∀ v ∈ U, alpha G (boundarySet G U ord v) ≤ paperL) ∧
        (∑ v ∈ U, (forbiddenFamily G U ord v).card) ≤
          Fintype.card V * (Fintype.card V + 1) ^ paperL

/-- paper.tex 1904-1905, with `n` the number of vertices of `G`: the forest has at most `n`
edges, and for every choice `E ⊆ {v} \ P` the value `|E| + Σ_{u ∈ C_v} f_u(P_u(E))` of Eq. (8)
is at most `n`. -/
def forestSize : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord →
      (∑ v ∈ U, (children G ord v).card) ≤ Fintype.card V ∧
        ∀ v ∈ U, ∀ P E : Finset V, E ⊆ {v} \ P →
          choiceValue G U ord v P E ≤ Fintype.card V

/-! ## Further in-text claims of Sections 1-5 -/

/-- paper.tex 354, 429, 993: for adjacent `x`, `r`, the set `U(x,r)` contains neither `x` nor
`r`. -/
def unionAvoidsPair : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x r : V), G.Adj x r →
      x ∉ unionIn G S x r ∧ r ∉ unionIn G S x r ∧ x ∉ touched G x r ∧ r ∉ touched G x r

/-- paper.tex 451 and 838-840: a graph with an edge has exactly one ordered pair of adjacent
vertices minimizing `(|U(x,r)|, x, r)` lexicographically. -/
def chosenPairExists : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), (∃ x ∈ S, ∃ r ∈ S, G.Adj x r) →
      (∃ x r, IsChosenPair G S x r) ∧
      ∀ x r x' r', IsChosenPair G S x r → IsChosenPair G S x' r' → x = x' ∧ r = r'

/-- paper.tex 458: in an even-hole-free graph, a vertex of `U(x,r)` that is not covered in
`G[U ∪ N(U) ∪ {x}]` gives a pair `(x', r')` of adjacent vertices with
`U(x',r') ⊊ U(x,r)`. -/
def coveredOrSmaller : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ x r : V, G.Adj x r → ∀ y ∈ touched G x r,
      CoveredIn G (EHFMinimumEdge.host G x (touched G x r)) y ∨
        ∃ x' r', G.Adj x' r' ∧ touched G x' r' ⊂ touched G x r

/-- paper.tex 489: initially no vertex is deleted, so `N_H(C) = ∅` for every component `C` of
`H`. -/
def initialBoundary : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V), ∀ C ∈ scanPieces G U, rim G U C = ∅

/-- paper.tex 496, 961, 1558: during the procedure on a hub-free even-hole-free `H = G[U]`,
whenever the first pair `(C,T)` needs a new set (`C ∩ T = ∅`), `α_H(N_H(C)) ≤ 2K+1`; every
component `C` in the list has `α_H(N_H(C)) ≤ L`; and no vertex of `N_H(C)` lies in a component
of the list (all of them have been deleted). -/
def freshBound : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ U : Finset V, HubFree G U →
      ∀ q, QueueReachable G U q →
        (∀ C T rest, q = (C, T) :: rest → C ∩ T = ∅ → alpha G (rim G U C) ≤ 2 * paperK + 1) ∧
        (∀ e ∈ q, alpha G (rim G U e.1) ≤ paperL) ∧
        ∀ e ∈ q, ∀ e' ∈ q, Disjoint (rim G U e.1) e'.1

/-- paper.tex 1766: the procedure makes at most one search before appending each vertex. -/
def searchCount : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (q : List (Finset V × Finset V)) (out : List V),
      (OrderRun G U q out ↔ ∃ s, OrderRunSearches G U q out s) ∧
      ∀ s, OrderRunSearches G U q out s → s ≤ out.length

/-- paper.tex 474-475: if a component `C` of `H - X` has `α_H(N_H(C)) ≤ L`, the independent
sets of deleted vertices (subsets of `X`) forbid at most `(n+1)^L` different sets of vertices
of `C`, where `n` is the number of vertices of `G`. -/
def prefixKeyCount : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X C : Finset V), X ⊆ U → Piece G (U \ X) C → alpha G (rim G U C) ≤ paperL →
      ∀ F : Finset (Finset V),
        (∀ P ∈ F, ∃ T, T ⊆ X ∧ Independent G T ∧ P = C ∩ rim G U T) →
          F.card ≤ (Fintype.card V + 1) ^ paperL

/-- paper.tex 538: the vertex set of the subtree of `v` in the forest is `D_v`. -/
def subtreeDescendants : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ v ∈ U, ∀ u,
      u ∈ subtreeSet G ord v ↔
        Relation.ReflTransGen (fun a b => b ∈ children G ord a) v u

/-- paper.tex 541 and 1052-1058: the members of `𝒫_v` are the sets of vertices of `D_v` forbidden
by the independent sets `I` of `H` outside `D_v`, and an independent set `J ⊆ D_v` is
compatible with `I` exactly when it avoids the set forbidden by `I`. -/
def externalChoices : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ v ∈ U,
      (∀ P, P ∈ forbiddenFamily G U ord v ↔
        ∃ I, I ⊆ U \ subtreeSet G ord v ∧ Independent G I ∧
          P = subtreeSet G ord v ∩ rim G U I) ∧
      ∀ I J : Finset V, I ⊆ U \ subtreeSet G ord v → Independent G I →
        J ⊆ subtreeSet G ord v → Independent G J →
          (Independent G (I ∪ J) ↔ Disjoint J (subtreeSet G ord v ∩ rim G U I))

/-- paper.tex 774: the empty set is a clique. -/
def emptyClique : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsComplete G (∅ : Finset V)

/-- paper.tex 853 and 1665: if `U = ∅`, the empty set is the only maximum independent set of
`H`, there are no roots, the procedure returns the empty ordering, the dynamic program answers
yes, and the round deletes `x` and no other vertex. -/
def emptyUnionStep : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ I : Finset V, IsMaximumIndependent G ∅ I ↔ I = ∅) ∧
    alpha G (∅ : Finset V) = 0 ∧
    ProcedureOrder G ∅ [] ∧
    (∀ (ord : List V) (A : Finset V), ProcedureOrder G ∅ ord →
      ord = [] ∧ roots G ∅ ord = ∅ ∧ tableAnswer G ∅ ord A) ∧
    ∀ (S : Finset V) (x r : V), IsChosenPair G S x r → unionIn G S x r = ∅ →
      Step G S (S.erase x) ∧ ∀ S', Step G S S' → S' = S.erase x

/-- Example 3.1, paper.tex 888: every hole containing `9` consists of `9` and a path of length
three of the nine-cycle between two consecutive neighbors of `9`; in particular it has length
five. -/
def exampleHoles : Prop :=
  ∀ (p : ℕ → Fin 10) (n : ℕ), Rim exampleGraph Finset.univ p n → (∃ i < n, p i = 9) →
    n = 5 ∧
      ((∀ i < n, p i ∈ ({9, 0, 1, 2, 3} : Finset (Fin 10))) ∨
        (∀ i < n, p i ∈ ({9, 3, 4, 5, 6} : Finset (Fin 10))) ∨
        (∀ i < n, p i ∈ ({9, 6, 7, 8, 0} : Finset (Fin 10))))

/-- Example 3.1, paper.tex 877-878 and 895-899, Figure 3: `G[U(9,0)]` has the two components `{1,2}`
and `{7,8}`. -/
def exampleComponents : Prop :=
  Piece exampleGraph {1, 2, 7, 8} {1, 2} ∧ Piece exampleGraph {1, 2, 7, 8} {7, 8}

/-- Example 3.1, paper.tex 899-904: the first round of the algorithm on the example deletes `9`,
and no other first-round outcome is possible. -/
def exampleStep : Prop :=
  Step exampleGraph Finset.univ (Finset.univ.erase 9) ∧
    ∀ S', Step exampleGraph Finset.univ S' → S' = Finset.univ.erase 9

/-- paper.tex 641: a proper wheel of an induced subgraph is a proper wheel, with the same rim
and center, of every larger induced subgraph. -/
def properWheelInduced : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W J : Finset V) (p : ℕ → V) (n : ℕ) (v : V), W ⊆ J →
      IsProperWheel G W p n v → IsProperWheel G J p n v

/-- paper.tex 641: a loaded pyramid of an induced subgraph is a loaded pyramid, with the same
paths, of every larger induced subgraph. -/
def loadedPyramidInduced : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W J : Finset V) (a b₁ v b₃ : V) (S : EHFHub.ShortPyramid G W a b₁ v b₃)
    (g : ℕ → V) (d : ℕ), W ⊆ J → EHFHub.Loads G S g d →
      ∃ S' : EHFHub.ShortPyramid G J a b₁ v b₃,
        S'.n₁ = S.n₁ ∧ S'.q₁ = S.q₁ ∧ S'.n₃ = S.n₃ ∧ S'.q₃ = S.q₃ ∧ EHFHub.Loads G S' g d

/-- paper.tex 641, with "after possibly interchanging `P_1` and `P_3`" (paper.tex 627): a loaded
pyramid of an induced subgraph, in either orientation (`IsLoadedPyramid`), is a loaded pyramid
with the same paths of every larger induced subgraph. -/
def loadedPyramidInducedBoth : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W J : Finset V) (a b₁ v b₃ : V) (S : EHFHub.ShortPyramid G W a b₁ v b₃)
    (g : ℕ → V) (d : ℕ), W ⊆ J → IsLoadedPyramid G S g d →
      ∃ S' : EHFHub.ShortPyramid G J a b₁ v b₃,
        S'.n₁ = S.n₁ ∧ S'.q₁ = S.q₁ ∧ S'.n₃ = S.n₃ ∧ S'.q₃ = S.q₃ ∧ IsLoadedPyramid G S' g d

/-- paper.tex 1009-1010: a component of `H[D_v \ {v}]` with first vertex `u` remains a component
of the graph induced by the remaining vertices until `u` is deleted. -/
def childIntact : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ v ∈ U, ∀ u ∈ children G ord v,
      ∀ w ∈ laterSet ord v, w ≠ v → u ∈ laterSet ord w →
        Piece G (laterSet ord w) (region G ((subtreeSet G ord v).erase v) u)

/-- Remark 3.2, paper.tex 1034: a vertex `z` of `B_u` occurs in the bag of every vertex `w` on
the way from `u` to `z` in the forest. -/
def remarkPath : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), IsOrdering U ord → ∀ u ∈ U, ∀ z ∈ boundarySet G U ord u,
      ∀ w ∈ U, u ∈ subtreeSet G ord w → w ∈ subtreeSet G ord z →
        z ∈ insert w (boundarySet G U ord w)

/-- Remark 3.2, paper.tex 1047: deleting a set `A` from every bag of a tree decomposition of `H`
gives a tree decomposition of `H - A` on the same tree. -/
def remarkRestriction : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) {ι : Type} (D : TreeDecomposition G U ι),
      ∃ D' : TreeDecomposition G (U \ A) ι, D'.tree = D.tree ∧ ∀ t, D'.bag t = D.bag t \ A

/-- Eq. (6), paper.tex 1131-1137, without subtraction: for adjacent `x`, `r`, `U = U(x,r)` and
`h(T) = α(R \ N(T))` (`EHFExchange.completion`, OrderedGoal 704):
`h(∅) = α(U) + α(R \ U)`, `h({r}) = α(U \ N(r)) + α(R \ U)`, hence
`h(∅) + α(U \ N(r)) = h({r}) + α(U)`. -/
def cancel : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x r : V),
    G.Adj x r →
      completion G x ∅ = alpha G (touched G x r) + alpha G (exterior G x \ touched G x r) ∧
      completion G x {r} =
        alpha G (touched G x r \ nbhd G r) + alpha G (exterior G x \ touched G x r) ∧
      completion G x ∅ + alpha G (touched G x r \ nbhd G r) =
        completion G x {r} + alpha G (touched G x r)

/-- Eq. (7), paper.tex 1150-1154: in an even-hole-free graph, for an independent set
`T ⊆ N(x)` containing `r` and `S = T \ {r}`: `h(T) + h(∅) ≤ h(S) + h({r})`. -/
def exchange : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (x r : V) (T : Finset V), T ⊆ nbhd G x → Independent G T → r ∈ T →
      completion G x T + completion G x ∅ ≤ completion G x (T.erase r) + completion G x {r}

/-- paper.tex 1781: when `v` is processed after the vertices of the list `ys`, rule (2) gives at
most one set for each vertex of `ys` nonadjacent to `v` and rule (3) the empty set, at most
`ys.length + 1` sets; hence the family grows by at most `ys.length + 1` members. The Prop does
not require `ys` to be duplicate-free or to omit `v`. When `ys` lists the processed vertices of a
graph on at most `n` vertices, each once and without `v`, then `ys.length + 1 ≤ n`, the bound of
the paper. -/
def poolStep : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (ys : List V),
      ((ys.toFinset.filter (fun u => ¬ G.Adj v u)).card + 1 ≤ ys.length + 1) ∧
      (cliqueFamilyOfList G (v :: ys)).card ≤ (cliqueFamilyOfList G ys).card + ys.length + 1

/-- paper.tex 1872: each `P ∈ 𝒫_v` gives at most two sets `P_u(E)`: there are at most two choices
`E ⊆ {v} \ P`, and the sets `P_u(E) = D_u ∩ (P ∪ N_H(E))` that they give at a vertex `u` form a
family of at most two members. Stated for all vertices `v` and `u` and every set `P`. -/
def twoChoices : Prop :=
  (∀ {V : Type} [DecidableEq V] (v : V) (P : Finset V), (({v} \ P).powerset).card ≤ 2) ∧
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (v u : V) (P : Finset V),
      ((({v} \ P).powerset).image (fun E => projection G U ord u P E)).card ≤ 2

/-- paper.tex 1937: `K ≥ 1`. -/
def kPositive : Prop := 1 ≤ paperK

/-- paper.tex 3652-3653: with vertex weights the second part of Lemma 4.1 fails: there are an
even-hole-free graph, positive weights and adjacent `x`, `r` such that the largest weight of an
independent set of `G[U(x,r)]` drops when `N(r)` is removed, yet deleting `r` decreases the
largest weight of an independent set of `G`. (The paper states this possibility without an
example.) -/
def weightedExchangeFails : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj) (w : V → ℕ) (x r : V),
    EvenHoleFree G ∧ G.Adj x r ∧ (∀ u, 0 < w u) ∧
      weightedAlpha G w (touched G x r \ nbhd G r) < weightedAlpha G w (touched G x r) ∧
      weightedAlpha G w (Finset.univ.erase r) < weightedAlpha G w Finset.univ

/-- paper.tex 921 and 1453: the family `𝒞(J)` may contain cliques that are not maximal: for
every nonempty `J` it contains one (the empty set, added by rule (3)). -/
def familyNonMaximal : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), J.Nonempty →
      ∃ C, C ∈ cliqueFamily G J ∧ IsComplete G C ∧ ¬ IsMaximalClique G J C

end Statement

end

end EHFPaper

/-! ## Further in-text claims of Sections 1-5 (continued) -/

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Statement

/-- paper.tex 1656 and 1049: a maximum independent set of `H = G[U]` consists of a maximum
independent set in each component; for every ordering, `α(H)` is the sum of `α(D_v)` over the
roots, and the first entries of the tables at the roots add up to it. -/
def componentMaximum : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V),
      (∀ I : Finset V, IsMaximumIndependent G U I ↔
        I ⊆ U ∧ ∀ C, Piece G U C → IsMaximumIndependent G C (I ∩ C)) ∧
      ∀ ord : List V, IsOrdering U ord →
        alpha G U = ∑ v ∈ roots G U ord, alpha G (subtreeSet G ord v) ∧
        ∀ A : Finset V, ∑ v ∈ roots G U ord, (computedTables G U ord A v ∅).1 = alpha G U

/-- paper.tex 433: for adjacent `x`, `r`, if `α(U(x,r) \ N(r)) = α(U(x,r))`, some independent
set containing `r` is at least as large as every independent set containing `x`. -/
def noLossWitness : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x r : V),
    G.Adj x r → alpha G (touched G x r \ nbhd G r) = alpha G (touched G x r) →
      ∃ J : Finset V, Independent G J ∧ r ∈ J ∧
        ∀ I : Finset V, Independent G I → x ∈ I → I.card ≤ J.card

/-- paper.tex 436 and 3652: in an even-hole-free graph, if `α(U(x,r) \ N(r)) < α(U(x,r))`, then
for every independent `T ⊆ N(x)` containing `r`, `h(T \ {r}) ≥ h(T) + 1`, where
`h = EHFExchange.completion`. -/
def strictExchange : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (x r : V) (T : Finset V), G.Adj x r → T ⊆ nbhd G x →
      Independent G T → r ∈ T →
      alpha G (touched G x r \ nbhd G r) < alpha G (touched G x r) →
        completion G x T + 1 ≤ completion G x (T.erase r)

/-- paper.tex 1847: for the ordering constructed on a hub-free even-hole-free `H = G[U]`, every
independent set `T ⊆ B_v` has at most `L` vertices. -/
def boundaryIndependentSmall : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ (U : Finset V) (ord : List V), HubFree G U → ProcedureOrder G U ord →
      ∀ v ∈ U, ∀ T : Finset V, T ⊆ boundarySet G U ord v → Independent G T →
        T.card ≤ paperL

/-- paper.tex 1853: `binom(m, j) ≤ m^j` for `0 ≤ j ≤ m`. -/
def chooseLePow : Prop :=
  ∀ m j : ℕ, j ≤ m → Nat.choose m j ≤ m ^ j

/-- paper.tex 323-329, the counting fact: if `α(B) ≤ b`, every independent subset of `B` has at
most `b` vertices and `B` has at most `(|B|+1)^b` independent subsets
(`EHFInterfaces.independentFamily`). -/
def independentSubsetCount : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (b : ℕ), alpha G B ≤ b →
      (∀ T : Finset V, T ⊆ B → Independent G T → T.card ≤ b) ∧
        (independentFamily G B).card ≤ (B.card + 1) ^ b

/-- paper.tex 613-615: every prism is a near-prism. -/
def prismNearPrism : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a b : Fin 3 → V), IsPrism G J a b → IsNearPrism G J a b

/-- paper.tex 613 with 1302: an even-hole-free graph contains no prism. -/
def noPrism : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ¬ HasPrism G Finset.univ

/-- paper.tex 596: for two vertices `u = p i`, `v = p j` of an induced path `P`, the subpath
`uPv` is an induced path from `u` to `v`, in either direction, and its vertices are the
vertices of `P` between the two positions. -/
def subpathIsPath : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (x y : V) (P : Route G J x y) (i j : ℕ), i ≤ P.n → j ≤ P.n →
      OnPath G J (subpath P.p i j) (subpathLength i j + 1) ∧
      subpath P.p i j 0 = P.p i ∧ subpath P.p i j (subpathLength i j) = P.p j ∧
      (∀ k, k ≤ subpathLength i j → ∃ m, min i j ≤ m ∧ m ≤ max i j ∧
        subpath P.p i j k = P.p m) ∧
      ∀ m, min i j ≤ m → m ≤ max i j → ∃ k, k ≤ subpathLength i j ∧ subpath P.p i j k = P.p m

/-- paper.tex 249 and 267: with weight one on every vertex, the optimum of the weighted problem is
the independence number. -/
def unitWeights : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), maxWeight G (fun _ : V => (1 : ℕ)) S = alpha G S

/-- paper.tex 315 with Remark 3.2 (paper.tex 479, 1029-1040): a hub-free even-hole-free graph
`G[U]` has a tree decomposition whose bags have independence number at most `L + 1`, so its
tree-independence number is at most `L + 1`. The order on `V` is the labelling used by the
ordering procedure. -/
def treeIndependenceBound : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ U : Finset V, HubFree G U →
      HasBagBound G U (paperL + 1) ∧ treeIndependenceNumber G U ≤ paperL + 1

end Statement

end

end EHFPaper
