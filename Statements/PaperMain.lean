import Statements.PaperAlgoFacts
import Statements.PaperAlgoFactsB
import Statements.PaperAlgoFactsC
import Statements.PaperAlgorithm
import Statements.PaperAlgorithmExtra
import Statements.PaperAlgorithmFinal
import Statements.PaperCliques
import Statements.PaperFinalFacts
import Statements.PaperIntegration
import Statements.PaperIntroFacts
import Statements.PaperIntroFactsB
import Statements.PaperOrder
import Statements.PaperS6bCentres
import Statements.PaperS6bChanges
import Statements.PaperS6bLocalA
import Statements.PaperS6bLocalB
import Statements.PaperS6bNaming
import Statements.PaperS6bZone
import Statements.PaperSec6Bridged
import Statements.PaperSec6Extra
import Statements.PaperSec6ExtraB
import Statements.PaperSec6ExtraC
import Statements.PaperSec6ExtraD
import Statements.PaperSec6Local
import Statements.PaperSec6Proofs
import Statements.PaperSec6TD
import Statements.PaperSec6Two
import Statements.PaperSmallFacts
import Statements.PaperSmallFacts2
import Statements.PaperTreeDecomp
import Statements.PaperWheel

/-!
# All statements of the paper in one theorem

`AllPaperStatements` has one field for every formalized statement (namespaces `EHFPaper.Statement` and
`EHFPaper.Cited`) of `PaperStatements`, `PaperSec6`, `PaperTreeDecomp`, `PaperAlgoFactsC`, `PaperIntroFacts`, `PaperIntroFactsB`, `PaperSec6Extra`, `PaperSec6ExtraB`, `PaperSec6ExtraC`, `PaperSec6ExtraD`, and
`all_paper_statements` fills every field with the theorem that proves it. The four helper
predicates of `Cited.connector` (`ConnectsThree`, `ConnectorA`, `ConnectorB`, `ConnectorC`) are
definitions, not statements, and have no field. Statements of the paper without a proposition
in these modules are not covered.

| Field | File | Statement (start of its docstring) | Proved in |
|---|---|---|---|
| `cited_chudnovskySeymour` | PaperStatements | Observation cited in the proof of Lemma 4.3, paper.tex 1302: an even-hole-free graph contains no … | PaperWheel |
| `cited_properWheel` | PaperStatements | Proper wheel theorem, paper.tex 1315-1317, for even-hole-free graphs: if `G` is even-hole-free … | PaperWheel |
| `cited_wagon` | PaperStatements | Coloring theorem cited in the proof of Lemma 4.7, paper.tex 1494: if the subgraph induced by `Y` … | PaperCliques |
| `cited_farber` | PaperStatements | paper.tex 918: in a graph with no induced four-cycle the number of maximal cliques is at most … | PaperCliques |
| `mainTheorem` | PaperStatements | Theorem 1.1, paper.tex 277-280, functional part: on every even-hole-free graph, with any order … | PaperAlgorithmFinal |
| `chordalEvenHoleFree` | PaperStatements | paper.tex 254: every chordal graph is even-hole-free. | PaperSmallFacts |
| `oddCycle` | PaperStatements | paper.tex 257: an odd cycle of length at least five (the whole graph is the cycle … | PaperSmallFacts |
| `unionIndependentForest` | PaperStatements | paper.tex 307: in an even-hole-free graph the union of two independent sets induces a forest. | PaperSmallFacts |
| `starExample` | PaperStatements | paper.tex 350: in a star with center `x` and at least two leaves, deleting `x` keeps the … | PaperSmallFacts |
| `pathParity` | PaperStatements | paper.tex 441: in an even-hole-free graph, an induced path joining two nonadjacent neighbors of … | PaperSmallFacts |
| `heavyBramble` | PaperStatements | paper.tex 504 and 1526-1528: if `B ⊆ J` and `α(B) ≤ 2K+1`, the connected sets `Y` of `G[J]` with … | PaperSmallFacts |
| `heavyHitIffBalanced` | PaperStatements | paper.tex 508 and 1530: a subset of `J` meets every member of that bramble exactly when it is a … | PaperSmallFacts |
| `noFourCycle` | PaperStatements | paper.tex 521: an even-hole-free graph has no induced cycle of length four. | PaperCliques |
| `alphaEmpty` | PaperStatements | paper.tex 588: `α_G(∅) = 0`. | PaperSmallFacts |
| `inducedEvenHoleFree` | PaperStatements | paper.tex 600: every induced subgraph of an even-hole-free graph is even-hole-free. | PaperSmallFacts |
| `hubInduced` | PaperStatements | paper.tex 641: a vertex that is a hub in an induced subgraph is a hub in every larger induced … | PaperSmallFacts |
| `hubFreeInduced` | PaperStatements | paper.tex 647: every induced subgraph of a hub-free graph is hub-free. | PaperSmallFacts |
| `atomConnected` | PaperStatements | paper.tex 774: every atom is connected. | PaperSmallFacts |
| `unionBoundary` | PaperStatements | paper.tex 831: every vertex outside `U(x,r)` with a neighbor in `U(x,r)` is adjacent to `x`. … | PaperSmallFacts |
| `emptyUnion` | PaperStatements | paper.tex 853: the empty graph has a maximum independent set avoiding `A`. | PaperAlgorithm |
| `exampleEvenHoleFree` | PaperStatements | Example 3.1, paper.tex 888: the graph is even-hole-free. | PaperSmallFacts |
| `exampleCycleVertices` | PaperStatements | Example 3.1, paper.tex 892: for each `x` on the nine-cycle, `G - N[x]` is connected, has six or … | PaperSmallFacts |
| `exampleCenter` | PaperStatements | Example 3.1, paper.tex 895: `G - N[9]` consists of the three disjoint edges `12`, `45`, `78`, … | PaperSmallFacts |
| `exampleChoice` | PaperStatements | Example 3.1, paper.tex 899: with the labels `0, …, 9` the algorithm chooses the pair `(9, 0)`, … | PaperSmallFacts |
| `exampleSets` | PaperStatements | Example 3.1, paper.tex 902-904: `{1, 8}` and `{2, 7}` are maximum independent sets of the union, … | PaperSmallFacts |
| `exampleDeletion` | PaperStatements | Example 3.1, paper.tex 899-904: some ordering of the union `{1, 2, 7, 8}` is produced by the … | PaperSmallFacts2 |
| `exampleHub` | PaperStatements | paper.tex 464-465: the graph of Example 3.1 is not hub-free: `9` is the center of a proper … | PaperSmallFacts |
| `constants` | PaperStatements | paper.tex 939-942: `K = 23 (c(29) + c(2)) = 10074` and `L = 3K + 1 = 30223`. | PaperSmallFacts |
| `chosenBlockSmall` | PaperStatements | paper.tex 970: if `H[D ∪ N_H(D)]` has no induced four-cycle and the search chooses the new set … | PaperSmallFacts2 |
| `childrenPartition` | PaperStatements | paper.tex 1001 and 1005-1020, with Eq. (4): for every ordering of the vertices of `H = G[U]` and … | PaperSmallFacts |
| `uniqueParent` | PaperStatements | paper.tex 1005 and 1020-1021: every vertex that is not a root has exactly one parent, and every … | PaperSmallFacts |
| `remarkTreeDecomposition` | PaperStatements | Remark 3.2, paper.tex 1029-1037: for every ordering of the vertices of a nonempty `H = G[U]` there … | PaperSmallFacts |
| `remarkLaterEndpoint` | PaperStatements | Remark 3.2, paper.tex 1031: each edge of `H` occurs in the bag of its later endpoint. | PaperSmallFacts |
| `remarkBags` | PaperStatements | Remark 3.2, paper.tex 1040: for the ordering that the procedure constructs on a hub-free … | PaperSmallFacts2 |
| `avoidIff` | PaperStatements | Remark 3.2, paper.tex 1044: some maximum independent set of `H` avoids `A` if and only if … | PaperAlgorithm |
| `leafTable` | PaperStatements | paper.tex 1082-1084: at a leaf `v` of the forest, `D_v = {v}`; if `v ∈ P` the empty set is the … | PaperAlgorithm |
| `emptyUnionIff` | PaperStatements | paper.tex 1100: for adjacent `x`, `r`, `U(x,r) = ∅` if and only if `N[r] ⊆ N[x]`. | PaperSmallFacts |
| `replaceEndpoint` | PaperStatements | paper.tex 1103: if `N[r] ⊆ N[x]`, replacing `x` by `r` in an independent set containing `x` gives … | PaperAlgorithm |
| `safe` | PaperStatements | Lemma 4.1 (lem:safe), paper.tex 1110-1116: for adjacent `x`, `r` of an even-hole-free graph and … | PaperAlgorithm |
| `treeExample` | PaperStatements | paper.tex 1214-1217: in the tree with edges `xr, rd, rp, pq`, the components of `G - N[x]` are … | PaperSmallFacts |
| `coveredEquiv` | PaperStatements | paper.tex 1224-1225: the two forms of "covered" agree. | PaperAlgorithm |
| `host` | PaperStatements | Lemma 4.2 (lem:host), paper.tex 1235-1237: if `G` is even-hole-free and `U = U(x,r)` is … | PaperAlgorithm |
| `wheelParityA` | PaperStatements | Lemma 4.3 (lem:wheel-parity), part (a), paper.tex 1288-1296: an even-hole-free graph contains … | PaperWheel |
| `wheelParityB` | PaperStatements | Lemma 4.3 (lem:wheel-parity), part (b), paper.tex 1288-1296: in an even-hole-free graph, a … | PaperWheel |
| `wheel` | PaperStatements | Lemma 4.4 (lem:wheel), paper.tex 1322-1324: a vertex covered in an even-hole-free graph is not … | PaperWheel |
| `noHub` | PaperStatements | Lemma 4.5 (lem:nohub), first sentence, paper.tex 1336-1338: a vertex covered in an … | PaperWheel |
| `noHubSubset` | PaperStatements | Lemma 4.5 (lem:nohub), second sentence, paper.tex 1341: if every vertex of `U` is covered in an … | PaperWheel |
| `chosenHubFree` | PaperStatements | paper.tex 1443 and 462: for a pair chosen with `U(x,r)` inclusion-minimal in an even-hole-free … | PaperIntegration |
| `pool` | PaperStatements | Lemma 4.6 (lem:pool), paper.tex 1456-1458: if `J` has `s` vertices and no induced four-cycle, … | PaperCliques |
| `cliqueCover` | PaperStatements | Lemma 4.7 (lem:cliquecover), paper.tex 1485-1488: if `J` has no induced four-cycle and … | PaperCliques |
| `globalHit` | PaperStatements | Lemma 4.8 (lem:globalhit), paper.tex 1503-1505: in a hub-free even-hole-free graph `J`, every … | PaperOrder |
| `balanced` | PaperStatements | Lemma 4.9 (lem:balanced), paper.tex 1513-1516, functional part: if `J` is hub-free and … | PaperOrder |
| `order` | PaperStatements | Theorem 4.10 (thm:order), paper.tex 1546-1551, functional part: on a hub-free even-hole-free … | PaperOrder |
| `projectionLemma` | PaperStatements | Lemma 4.11 (lem:projection), paper.tex 1599-1601: for each vertex `v` of `H`, the family … | PaperAlgorithm |
| `score` | PaperStatements | Lemma 4.12 (lem:score), paper.tex 1624-1634: for `v ∈ V(H)` and `P ∈ 𝒫_v`: (a) `f_v(P)` is the … | PaperAlgorithm |
| `rootFamily` | PaperStatements | paper.tex 1653: for each root `v`, `D_v` is a component of `H` and `𝒫_v = {∅}`. | PaperAlgorithm |
| `result` | PaperStatements | Eq. (9), paper.tex 1659-1665: `α(H - A) = α(H)` if and only if `∅ ∈ 𝒬_v` for every root `v`. | PaperAlgorithm |
| `tablesCorrect` | PaperStatements | paper.tex 1696: the dynamic program computes `f_v` and `𝒬_v`: the table at `v` stores an entry … | PaperAlgorithm |
| `correct` | PaperStatements | Proposition 4.13 (prop:correct), paper.tex 1674-1680: for every `n`-vertex even-hole-free graph, … | PaperAlgorithmFinal |
| `loopInvariant` | PaperStatements | paper.tex 1685: at the beginning of each iteration `α(G_0[S]) = α(G_0)`: every vertex set … | PaperAlgorithm |
| `stepPreserves` | PaperStatements | paper.tex 1699-1701: each deletion preserves the independence number of the current graph. | PaperAlgorithm |
| `loopPostcondition` | PaperStatements | paper.tex 1704-1705: a run of the main loop from `S` is a sequence of rounds that ends with an … | PaperAlgorithm |
| `stepProgress` | PaperStatements | paper.tex 344-346 and 1704: in a graph with an edge a round of the main loop is possible (for an … | PaperAlgorithmFinal |
| `pairCount` | PaperStatements | paper.tex 1742: a graph on `n` vertices has at most `n(n-1)` ordered pairs of adjacent vertices. | PaperAlgoFacts |
| `poolStages` | PaperStatements | paper.tex 1776: at every stage of its construction, the family `𝒞(J)` of a graph `J` with at … | PaperCliques |
| `subfamilyCount` | PaperStatements | paper.tex 1797: the search examines at most `(n+1)^{2K}` subfamilies (for every graph `J` with … | PaperCliques |
| `balanceTest` | PaperStatements | paper.tex 1808-1811: a union `Z ⊆ V(J)` fails Eq. (3) if and only if some `(K+1)`-subset of … | PaperAlgoFacts |
| `keyCount` | PaperStatements | Eq. (10), paper.tex 1844-1853, in a stronger form: for `H = G[U]`, if `α_H(B_v) ≤ L`, then … | PaperAlgoFacts |
| `keyCountGlobal` | PaperStatements | Eq. (10), paper.tex 1844-1853, with the number `n` of vertices of the whole graph in place of … | PaperAlgoFacts |
| `pairCountIn` | PaperStatements | paper.tex 1742, for the current graph `G[S]`: it has at most `\|S\| (\|S\| - 1)` ordered pairs of … | PaperAlgoFacts |
| `subtreeComponent` | PaperStatements | paper.tex 1844: for `v = v_i`, the set `D_v` is a component of `H - {v_1, …, v_{i-1}}`. | PaperSmallFacts |
| `archive` | PaperStatements | Eq. (11), paper.tex 1844 and 1858-1861: for an even-hole-free graph `G`, a vertex set `U` with … | PaperAlgoFactsB |
| `forestSize` | PaperStatements | paper.tex 1904-1905, with `n` the number of vertices of `G`: the forest has at most `n` edges, … | PaperSmallFacts |
| `unionAvoidsPair` | PaperStatements | paper.tex 354, 429, 993: for adjacent `x`, `r`, the set `U(x,r)` contains neither `x` nor `r`. | PaperAlgoFacts |
| `chosenPairExists` | PaperStatements | paper.tex 451 and 838-840: a graph with an edge has exactly one ordered pair of adjacent … | PaperAlgorithm |
| `coveredOrSmaller` | PaperStatements | paper.tex 458: in an even-hole-free graph, a vertex of `U(x,r)` that is not covered in … | PaperAlgoFacts |
| `initialBoundary` | PaperStatements | paper.tex 489: initially no vertex is deleted, so `N_H(C) = ∅` for every component `C` of `H`. | PaperAlgoFacts |
| `freshBound` | PaperStatements | paper.tex 496, 961, 1558: during the procedure on a hub-free even-hole-free `H = G[U]`, whenever … | PaperAlgoFactsB |
| `searchCount` | PaperStatements | paper.tex 1766: the procedure makes at most one search before appending each vertex. | PaperAlgoFacts |
| `prefixKeyCount` | PaperStatements | paper.tex 474-475: if a component `C` of `H - X` has `α_H(N_H(C)) ≤ L`, the independent sets of … | PaperAlgoFacts |
| `subtreeDescendants` | PaperStatements | paper.tex 538: the vertex set of the subtree of `v` in the forest is `D_v`. | PaperAlgoFactsB |
| `externalChoices` | PaperStatements | paper.tex 541 and 1052-1058: the members of `𝒫_v` are the sets of vertices of `D_v` forbidden by … | PaperAlgoFacts |
| `emptyClique` | PaperStatements | paper.tex 774: the empty set is a clique. | PaperAlgoFacts |
| `emptyUnionStep` | PaperStatements | paper.tex 853 and 1665: if `U = ∅`, the empty set is the only maximum independent set of `H`, … | PaperAlgorithm |
| `exampleHoles` | PaperStatements | Example 3.1, paper.tex 888: every hole containing `9` consists of `9` and a path of length three … | PaperSmallFacts |
| `exampleComponents` | PaperStatements | Example 3.1, paper.tex 877-878 and 895-899, Figure 3: `G[U(9,0)]` has the two components `{1,2}` … | PaperSmallFacts |
| `exampleStep` | PaperStatements | Example 3.1, paper.tex 899-904: the first round of the algorithm on the example deletes `9`, and … | PaperSmallFacts2 |
| `properWheelInduced` | PaperStatements | paper.tex 641: a proper wheel of an induced subgraph is a proper wheel, with the same rim and … | PaperAlgoFacts |
| `loadedPyramidInduced` | PaperStatements | paper.tex 641: a loaded pyramid of an induced subgraph is a loaded pyramid, with the same paths, … | PaperAlgoFacts |
| `loadedPyramidInducedBoth` | PaperStatements | paper.tex 641, with "after possibly interchanging `P_1` and `P_3`" (paper.tex 627): a loaded … | PaperAlgoFacts |
| `childIntact` | PaperStatements | paper.tex 1009-1010: a component of `H[D_v \ {v}]` with first vertex `u` remains a component of … | PaperSmallFacts |
| `remarkPath` | PaperStatements | Remark 3.2, paper.tex 1034: a vertex `z` of `B_u` occurs in the bag of every vertex `w` on the … | PaperSmallFacts |
| `remarkRestriction` | PaperStatements | Remark 3.2, paper.tex 1047: deleting a set `A` from every bag of a tree decomposition of `H` … | PaperSmallFacts |
| `cancel` | PaperStatements | Eq. (6), paper.tex 1131-1137, without subtraction: for adjacent `x`, `r`, `U = U(x,r)` and … | PaperAlgorithm |
| `exchange` | PaperStatements | Eq. (7), paper.tex 1150-1154: in an even-hole-free graph, for an independent set `T ⊆ N(x)` … | PaperAlgorithm |
| `poolStep` | PaperStatements | paper.tex 1781: when `v` is processed after the vertices of the list `ys`, rule (2) gives at … | PaperAlgoFacts |
| `twoChoices` | PaperStatements | paper.tex 1872: each `P ∈ 𝒫_v` gives at most two sets `P_u(E)`: there are at most two choices … | PaperAlgoFacts |
| `kPositive` | PaperStatements | paper.tex 1937: `K ≥ 1`. | PaperAlgoFacts |
| `weightedExchangeFails` | PaperStatements | paper.tex 3652-3653: with vertex weights the second part of Lemma 4.1 fails: there are an … | PaperAlgoFacts |
| `familyNonMaximal` | PaperStatements | paper.tex 921 and 1453: the family `𝒞(J)` may contain cliques that are not maximal: for every … | PaperAlgoFacts |
| `componentMaximum` | PaperStatements | paper.tex 1656 and 1049: a maximum independent set of `H = G[U]` consists of a maximum … | PaperAlgorithmExtra |
| `noLossWitness` | PaperStatements | paper.tex 433: for adjacent `x`, `r`, if `α(U(x,r) \ N(r)) = α(U(x,r))`, some independent set … | PaperAlgorithmExtra |
| `strictExchange` | PaperStatements | paper.tex 436 and 3652: in an even-hole-free graph, if `α(U(x,r) \ N(r)) < α(U(x,r))`, then for … | PaperAlgorithmExtra |
| `boundaryIndependentSmall` | PaperStatements | paper.tex 1847: for the ordering constructed on a hub-free even-hole-free `H = G[U]`, every … | PaperAlgorithmExtra |
| `chooseLePow` | PaperStatements | paper.tex 1853: `binom(m, j) ≤ m^j` for `0 ≤ j ≤ m`. | PaperAlgorithmExtra |
| `independentSubsetCount` | PaperStatements | paper.tex 323-329, the counting fact: if `α(B) ≤ b`, every independent subset of `B` has at most … | PaperAlgorithmExtra |
| `prismNearPrism` | PaperStatements | paper.tex 613-615: every prism is a near-prism. | PaperFinalFacts |
| `noPrism` | PaperStatements | paper.tex 613 with 1302: an even-hole-free graph contains no prism. | PaperFinalFacts |
| `subpathIsPath` | PaperStatements | paper.tex 596: for two vertices `u = p i`, `v = p j` of an induced path `P`, the subpath `uPv` … | PaperFinalFacts |
| `unitWeights` | PaperStatements | paper.tex 249 and 267: with weight one on every vertex, the optimum of the weighted problem is … | PaperFinalFacts |
| `treeIndependenceBound` | PaperStatements | paper.tex 315 with Remark 3.2 (paper.tex 479, 1029-1040): a hub-free even-hole-free graph `G[U]` … | PaperFinalFacts |
| `cited_connector` | PaperSec6 | lem:connector (cited), paper.tex 2072-2080: for three distinct pairwise nonadjacent vertices and … | PaperSec6Proofs |
| `cited_motzkinStraus` | PaperSec6 | Corollary of Motzkin and Straus (cited), paper.tex 3305: for a nonempty graph and nonnegative … | PaperCliques |
| `routes` | PaperSec6 | lem:routes, paper.tex 1966-1968 (restated 2853-2855): in a hub-free even-hole-free graph `G[J]`, … | PaperSec6Bridged |
| `routesRemark` | PaperSec6 | paper.tex 1975-1976: an `N(a)`-`A` path, `A` an atom outside `N[a]`, does not contain `a`, and … | PaperS6bNaming |
| `namingWConnected` | PaperSec6 | paper.tex 1988: under the hypotheses of lem:route-naming, for every ordering the graph … | PaperS6bNaming |
| `armPyramid` | PaperSec6 | paper.tex 1998-2001: a `z`-arm `f` at the edge `u v` of an `xy`-path `P` with no neighbor of `z` … | PaperSec6Proofs |
| `routeNaming` | PaperSec6 | lem:route-naming, paper.tex 2041-2048 (restated 2680-2687): some ordering `x, y, z` of `N_H(a)` … | PaperSec6Bridged |
| `threeOnHole` | PaperSec6 | paper.tex 2056: in a hub-free even-hole-free graph, a vertex with at least three neighbors on a … | PaperS6bNaming |
| `twoOnHole` | PaperSec6 | paper.tex 2052-2053, the local form of Lemma 4.3(b) as Section 6 uses it: in an even-hole-free … | PaperSec6Two |
| `routesFirstVertices` | PaperSec6 | paper.tex 1972: the first vertices of three pairwise disjoint, pairwise anticomplete paths are … | PaperSec6Proofs |
| `pathHole` | PaperSec6 | paper.tex 2059-2060: for every `xy`-path `P` in `W`, the set `V(P) ∪ {a}` induces a hole `C(P)`, … | PaperSec6Bridged |
| `pathNeighbors` | PaperSec6 | paper.tex 2063-2066: if `z` has a neighbor on an `xy`-path `P` in `W`, then its neighbors on `P` … | PaperSec6Bridged |
| `routePyramid` | PaperSec6 | lem:route-pyramid, paper.tex 2086-2090: there is a pyramid with apex `a` whose constituent paths … | PaperSec6Local |
| `elementaryReverse` | PaperSec6 | paper.tex 2149: the reverse of an elementary change is an elementary change. | PaperS6bChanges |
| `routeChanges` | PaperSec6 | lem:route-changes, paper.tex 2222-2224: for every ordering, any two `xy`-paths in `W` are joined … | PaperSec6Bridged |
| `routeSeparated` | PaperSec6 | lem:route-separated, paper.tex 2274-2278: on a hole `c` of an even-hole-free graph, two … | PaperSec6Local |
| `routeLost` | PaperSec6 | lem:route-lost, paper.tex 2298-2301: `P`, `P'` related by an elementary change in the fixed … | PaperSec6Bridged |
| `routeSwitch` | PaperSec6 | lem:route-switch, paper.tex 2329-2332: `P` an `xy`-path in `W` with a neighbor of `z`; its … | PaperSec6Local |
| `routePair` | PaperSec6 | lem:route-pair, paper.tex 2371-2377: (a) if disjoint anticomplete paths in `W` lead from `x` and … | PaperSec6Local |
| `routeUniform` | PaperSec6 | lem:route-uniform, paper.tex 2464-2467: if no ordering has a path with no neighbor of the third … | PaperSec6Bridged |
| `routeFirst` | PaperSec6 | lem:route-first, paper.tex 2490-2493: `Q` an `xy`-path in `W` with no neighbor of `z`; `f` a … | PaperSec6Bridged |
| `routeLoss` | PaperSec6 | lem:route-loss, paper.tex 2515-2523: `P`, `P'` with no neighbor of `z`, related by an elementary … | PaperSec6Bridged |
| `routeEnd` | PaperSec6 | lem:route-end, paper.tex 2571-2574: `P` an `xy`-path in `W` with no neighbor of `z`, `f` a … | PaperSec6Bridged |
| `routeDouble` | PaperSec6 | lem:route-double, paper.tex 2616-2619: `P`, `P'` with no neighbor of `z`, related by an … | PaperSec6Bridged |
| `zoneFacts` | PaperSec6 | paper.tex 2746-2753: for an ordering with the properties of lem:route-naming, a neighbor `t` of … | PaperSec6Bridged |
| `routeBoundary` | PaperSec6 | lem:route-boundary, paper.tex 2757-2760: with `U, T, M` defined from `t` and `P`, every … | PaperSec6Bridged |
| `routeCut` | PaperSec6 | lem:route-cut, paper.tex 2787-2789: for an ordering with the properties of lem:route-naming and … | PaperSec6Bridged |
| `routeCutComponents` | PaperSec6 | paper.tex 2842-2843: the equivalent form of the conclusion of lem:route-cut without pendant … | PaperS6bZone |
| `centres` | PaperSec6 | lem:centres, paper.tex 2896-2898 (restated 3171-3173): for every bramble in a hub-free … | PaperSec6Bridged |
| `pyramidSeparation` | PaperSec6 | lem:pyramid-separation, paper.tex 2917-2920: for a pyramid with apex `a` in a hub-free … | PaperSec6Bridged |
| `fiveTerminals` | PaperSec6 | lem:five-terminals, paper.tex 2984-2987: `P`, `B` as in Sec. 6.2.2 in a hub-free even-hole-free … | PaperSec6Bridged |
| `segmentSeparation` | PaperSec6 | lem:segment-separation, paper.tex 3066-3070: `P`, `B` as in Sec. 6.2.2, `I = p s … p t` a … | PaperSec6Bridged |
| `betaComponent` | PaperSec6 | paper.tex 3162-3167: for a bramble and a set `X` that does not hit it, the members disjoint from … | PaperS6bCentres |
| `localhit` | PaperSec6 | lem:localhit, paper.tex 3256-3259 (restated 3569-3572): for a nonempty bramble in `J - a` all of … | PaperSec6Bridged |
| `endpointcover` | PaperSec6 | lem:endpointcover, paper.tex 3286-3288: for `Y ⊆ J \ X` and `R ⊆ X × Y` with no five pairwise … | PaperSec6Bridged |
| `atomintercept` | PaperSec6 | lem:atomintercept, paper.tex 3356-3358: if `A ⊆ D` induces an atom and `N_J(C) ∩ A` is a clique … | PaperSec6Bridged |
| `bagNeighborsClique` | PaperSec6 | paper.tex 3427-3437: in a tree decomposition of `G[H]` whose bags induce atoms and whose … | PaperSec6TD |
| `localsupport` | PaperSec6 | lem:localsupport, paper.tex 3453-3456: for `Z ⊆ D` the graph `H_Z` is chordal; for a clique `M` … | PaperSec6Bridged |
| `inZFamilyIff` | PaperSec6 | paper.tex 3511-3513: for `Z ⊆ D`, `Z ∈ 𝒵` iff for every `Q ⊆ X` with `α(Q) ≤ 2` some member of … | PaperS6bLocalA |
| `traceBramble` | PaperSec6 | paper.tex 3534-3539 (in the proof of lem:localnesting): for `Z ⊆ D`, a connected set of `J - a` … | PaperS6bLocalB |
| `localnesting` | PaperSec6 | lem:localnesting, paper.tex 3523-3525: one can choose for each `Z ∈ 𝒵` a component `C_Z` of … | PaperSec6Bridged |
| `globalHitRestated` | PaperSec6 | lem:globalhit as restated in Sec. 6.4, paper.tex 3614-3616 (Lemma 4.8, 1503-1505): in a hub-free … | PaperOrder |
| `tdFactsA` | PaperTreeDecomp | Lemma 2.1(a), paper.tex 792. For a tree edge `s t`, a connected vertex set that meets a bag at a … | PaperTreeDecomp |
| `tdFactsB` | PaperTreeDecomp | Lemma 2.1(b), paper.tex 795. Every clique of the decomposed graph lies in some bag. | PaperTreeDecomp |
| `tdFactsC` | PaperTreeDecomp | Lemma 2.1(c), paper.tex 798. Every bramble of the decomposed graph is hit by some bag. | PaperTreeDecomp |
| `tdFacts` | PaperTreeDecomp | Lemma 2.1, paper.tex 788-801: the three facts on tree decompositions. | PaperTreeDecomp |
| `atomBagNeighbors` | PaperTreeDecomp | Sec. 6.3.3, paper.tex 3427-3434. In a tree decomposition whose adhesions are cliques, the … | PaperTreeDecomp |
| `atomBagAdhesion` | PaperTreeDecomp | Sec. 6.3.3, paper.tex 3429-3434. For a node `s` of a tree decomposition and a component `C` of … | PaperTreeDecomp |
| `cited_cliquePasting` | PaperTreeDecomp | Sec. 6.3.3, paper.tex 3416-3417. For a clique cutset `S` of `G[J]` and a component `C` of … | PaperTreeDecomp |
| `cited_atomDecomposition` | PaperTreeDecomp | Sec. 6.3.3, paper.tex 3414-3422. Every nonempty graph has a tree decomposition in which each bag … | PaperTreeDecomp |
| `cited_pastedFromAtoms` | PaperTreeDecomp | Sec. 6.3.3, paper.tex 3420. Repeating the pasting step, every nonempty graph is constructed … | PaperTreeDecomp |
| `cited_chordalCliqueTree` | PaperTreeDecomp | Sec. 6.3.3, paper.tex 3440-3441. Every chordal graph has a tree decomposition whose bags are … | PaperTreeDecomp |
| `shortestCycleEvenHole` | PaperAlgoFactsC | paper.tex 307: for independent sets `I₁`, `I₂` of any graph (no even-hole-free hypothesis), … | PaperAlgoFactsC |
| `pathWithCenterHole` | PaperAlgoFactsC | paper.tex 441: for nonadjacent neighbors `a ≠ b` of `x` and an induced `a`-`b` path `P` of any … | PaperAlgoFactsC |
| `weightedExchangeShortfall` | PaperAlgoFactsC | paper.tex 3652-3653, read as an existence claim: there are an even-hole-free graph, positive … | PaperAlgoFactsC |
| `cited_properWheelOnClass` | PaperIntroFacts | Proper wheel theorem, paper.tex 1315-1317, read literally: some class of finite graphs contains … | PaperIntroFacts |
| `maxWeightSpec` | PaperIntroFacts | paper.tex 249 (weighted problem): for weights `w` in a linearly ordered additive commutative … | PaperIntroFacts |
| `starCutsetChar` | PaperIntroFacts | paper.tex 293 (star cutset): `C` is a star cutset of the subgraph induced by `J` exactly when … | PaperIntroFacts |
| `starCutsetExamples` | PaperIntroFacts | paper.tex 293, examples of star cutsets: for `v ∈ J`, a set `C` with `v ∈ C ⊆ N_J[v]` is a star … | PaperIntroFacts |
| `capChar` | PaperIntroFacts | paper.tex 299 (cap): a hole `p 0, …, p (n-1)` of the subgraph induced by `J` and a vertex `c` of … | PaperIntroFacts |
| `parityCap` | PaperIntroFacts | Lemma 4.3(b), paper.tex 1293, with the cap of paper.tex 299: if the subgraph induced by `J` is … | PaperIntroFacts |
| `completeConventions` | PaperIntroFacts | paper.tex 582-583: `X` is complete (anticomplete) to `Y` when every vertex of `X` is adjacent … | PaperIntroFacts |
| `heavySeparatedWitness` | PaperIntroFacts | paper.tex 504: two disjoint sets joined by no edge, each meeting `B` in a set of independence … | PaperIntroFacts |
| `remarkBagsGeneral` | PaperIntroFactsB | Remark 3.2, paper.tex 1027-1040 (with 479): for every graph `H = G[U]` and every ordering of all … | PaperIntroFactsB |
| `noUniformOrdering` | PaperIntroFactsB | paper.tex 361 with 315-335 and Remark 3.2: if even-hole-free graphs have unbounded … | PaperIntroFactsB |
| `localhitCenter` | PaperSec6Extra | paper.tex 516 and 3253: for `Q ⊆ N_J(a)` with `α(Q) ≤ 2`, the set `Q ∪ {a}` has independence … | PaperSec6Extra |
| `chosenOrdering` | PaperSec6Extra | paper.tex 2131-2133 and 2482: under the hypotheses of lem:route-naming the choice rule can be … | PaperSec6Extra |
| `armSegmentEnd` | PaperSec6Extra | paper.tex 2510: an initial segment `f 0, …, f t` of a path that is a `z`-arm on the path `p` … | PaperSec6Extra |
| `traceFamilyMono` | PaperSec6Extra | paper.tex 3518: for `Z' ⊆ Z` every member of `𝓕_Z` is a member of `𝓕_{Z'}`: the trace `B ∩ X` of … | PaperSec6Extra |
| `fiveSelected` | PaperSec6ExtraB | paper.tex 2887 and 3058: `P`, `B` as in Sec. 6.2.2 in an even-hole-free graph `G[J]`, … | PaperSec6ExtraB |
| `segmentPyramid` | PaperSec6ExtraB | paper.tex 3060: under the hypotheses of lem:segment-separation there is a pyramid of `G[J]` two … | PaperSec6ExtraB |
| `contactSubpath` | PaperSec6ExtraC | paper.tex 2976-2977: a vertex with a neighbor on the path has exactly one contact subpath; for … | PaperSec6ExtraC |
| `endpointsSuffice` | PaperSec6ExtraC | paper.tex 3268: a set that contains at least one end of every `X`-`A` path of `G[J]` meets every … | PaperSec6ExtraC |
| `conflictSelf` | PaperSec6ExtraC | paper.tex 3276: each pair conflicts with itself. | PaperSec6ExtraC |
| `boundsAddUp` | PaperSec6ExtraC | paper.tex 3282: the two bounds of lem:endpointcover add up to the bound 29 of lem:localhit: the … | PaperSec6ExtraC |
| `segmentPyramidFromTerminals` | PaperSec6ExtraD | paper.tex 3058-3060 (lem:five-terminals 2984-2987, construction 3092-3146): under the hypotheses … | PaperSec6ExtraD |
| `componentsAnticomplete` | PaperSec6ExtraD | paper.tex 3164 (also 1168): two distinct components of `G[X]` are disjoint and no edge joins … | PaperSec6ExtraD |
| `strongBrambleFacts` | PaperSec6ExtraD | paper.tex 2902-2903: a strong bramble is a bramble, and the strong brambles of `G[J]` are … | PaperSec6ExtraD |
-/

namespace EHFPaper

/-- Every formalized statement of the paper listed below: one field per `Statement`/`Cited`
proposition. -/
structure AllPaperStatements : Prop where
  cited_chudnovskySeymour : EHFPaper.Cited.chudnovskySeymour
  cited_properWheel : EHFPaper.Cited.properWheel
  cited_wagon : EHFPaper.Cited.wagon
  cited_farber : EHFPaper.Cited.farber
  mainTheorem : EHFPaper.Statement.mainTheorem
  chordalEvenHoleFree : EHFPaper.Statement.chordalEvenHoleFree
  oddCycle : EHFPaper.Statement.oddCycle
  unionIndependentForest : EHFPaper.Statement.unionIndependentForest
  starExample : EHFPaper.Statement.starExample
  pathParity : EHFPaper.Statement.pathParity
  heavyBramble : EHFPaper.Statement.heavyBramble
  heavyHitIffBalanced : EHFPaper.Statement.heavyHitIffBalanced
  noFourCycle : EHFPaper.Statement.noFourCycle
  alphaEmpty : EHFPaper.Statement.alphaEmpty
  inducedEvenHoleFree : EHFPaper.Statement.inducedEvenHoleFree
  hubInduced : EHFPaper.Statement.hubInduced
  hubFreeInduced : EHFPaper.Statement.hubFreeInduced
  atomConnected : EHFPaper.Statement.atomConnected
  unionBoundary : EHFPaper.Statement.unionBoundary
  emptyUnion : EHFPaper.Statement.emptyUnion
  exampleEvenHoleFree : EHFPaper.Statement.exampleEvenHoleFree
  exampleCycleVertices : EHFPaper.Statement.exampleCycleVertices
  exampleCenter : EHFPaper.Statement.exampleCenter
  exampleChoice : EHFPaper.Statement.exampleChoice
  exampleSets : EHFPaper.Statement.exampleSets
  exampleDeletion : EHFPaper.Statement.exampleDeletion
  exampleHub : EHFPaper.Statement.exampleHub
  constants : EHFPaper.Statement.constants
  chosenBlockSmall : EHFPaper.Statement.chosenBlockSmall
  childrenPartition : EHFPaper.Statement.childrenPartition
  uniqueParent : EHFPaper.Statement.uniqueParent
  remarkTreeDecomposition : EHFPaper.Statement.remarkTreeDecomposition
  remarkLaterEndpoint : EHFPaper.Statement.remarkLaterEndpoint
  remarkBags : EHFPaper.Statement.remarkBags
  avoidIff : EHFPaper.Statement.avoidIff
  leafTable : EHFPaper.Statement.leafTable
  emptyUnionIff : EHFPaper.Statement.emptyUnionIff
  replaceEndpoint : EHFPaper.Statement.replaceEndpoint
  safe : EHFPaper.Statement.safe
  treeExample : EHFPaper.Statement.treeExample
  coveredEquiv : EHFPaper.Statement.coveredEquiv
  host : EHFPaper.Statement.host
  wheelParityA : EHFPaper.Statement.wheelParityA
  wheelParityB : EHFPaper.Statement.wheelParityB
  wheel : EHFPaper.Statement.wheel
  noHub : EHFPaper.Statement.noHub
  noHubSubset : EHFPaper.Statement.noHubSubset
  chosenHubFree : EHFPaper.Statement.chosenHubFree
  pool : EHFPaper.Statement.pool
  cliqueCover : EHFPaper.Statement.cliqueCover
  globalHit : EHFPaper.Statement.globalHit
  balanced : EHFPaper.Statement.balanced
  order : EHFPaper.Statement.order
  projectionLemma : EHFPaper.Statement.projectionLemma
  score : EHFPaper.Statement.score
  rootFamily : EHFPaper.Statement.rootFamily
  result : EHFPaper.Statement.result
  tablesCorrect : EHFPaper.Statement.tablesCorrect
  correct : EHFPaper.Statement.correct
  loopInvariant : EHFPaper.Statement.loopInvariant
  stepPreserves : EHFPaper.Statement.stepPreserves
  loopPostcondition : EHFPaper.Statement.loopPostcondition
  stepProgress : EHFPaper.Statement.stepProgress
  pairCount : EHFPaper.Statement.pairCount
  poolStages : EHFPaper.Statement.poolStages
  subfamilyCount : EHFPaper.Statement.subfamilyCount
  balanceTest : EHFPaper.Statement.balanceTest
  keyCount : EHFPaper.Statement.keyCount
  keyCountGlobal : EHFPaper.Statement.keyCountGlobal
  pairCountIn : EHFPaper.Statement.pairCountIn
  subtreeComponent : EHFPaper.Statement.subtreeComponent
  archive : EHFPaper.Statement.archive
  forestSize : EHFPaper.Statement.forestSize
  unionAvoidsPair : EHFPaper.Statement.unionAvoidsPair
  chosenPairExists : EHFPaper.Statement.chosenPairExists
  coveredOrSmaller : EHFPaper.Statement.coveredOrSmaller
  initialBoundary : EHFPaper.Statement.initialBoundary
  freshBound : EHFPaper.Statement.freshBound
  searchCount : EHFPaper.Statement.searchCount
  prefixKeyCount : EHFPaper.Statement.prefixKeyCount
  subtreeDescendants : EHFPaper.Statement.subtreeDescendants
  externalChoices : EHFPaper.Statement.externalChoices
  emptyClique : EHFPaper.Statement.emptyClique
  emptyUnionStep : EHFPaper.Statement.emptyUnionStep
  exampleHoles : EHFPaper.Statement.exampleHoles
  exampleComponents : EHFPaper.Statement.exampleComponents
  exampleStep : EHFPaper.Statement.exampleStep
  properWheelInduced : EHFPaper.Statement.properWheelInduced
  loadedPyramidInduced : EHFPaper.Statement.loadedPyramidInduced
  loadedPyramidInducedBoth : EHFPaper.Statement.loadedPyramidInducedBoth
  childIntact : EHFPaper.Statement.childIntact
  remarkPath : EHFPaper.Statement.remarkPath
  remarkRestriction : EHFPaper.Statement.remarkRestriction
  cancel : EHFPaper.Statement.cancel
  exchange : EHFPaper.Statement.exchange
  poolStep : EHFPaper.Statement.poolStep
  twoChoices : EHFPaper.Statement.twoChoices
  kPositive : EHFPaper.Statement.kPositive
  weightedExchangeFails : EHFPaper.Statement.weightedExchangeFails
  familyNonMaximal : EHFPaper.Statement.familyNonMaximal
  componentMaximum : EHFPaper.Statement.componentMaximum
  noLossWitness : EHFPaper.Statement.noLossWitness
  strictExchange : EHFPaper.Statement.strictExchange
  boundaryIndependentSmall : EHFPaper.Statement.boundaryIndependentSmall
  chooseLePow : EHFPaper.Statement.chooseLePow
  independentSubsetCount : EHFPaper.Statement.independentSubsetCount
  prismNearPrism : EHFPaper.Statement.prismNearPrism
  noPrism : EHFPaper.Statement.noPrism
  subpathIsPath : EHFPaper.Statement.subpathIsPath
  unitWeights : EHFPaper.Statement.unitWeights
  treeIndependenceBound : EHFPaper.Statement.treeIndependenceBound
  cited_connector : EHFPaper.Cited.connector
  cited_motzkinStraus : EHFPaper.Cited.motzkinStraus
  routes : EHFPaper.Statement.routes
  routesRemark : EHFPaper.Statement.routesRemark
  namingWConnected : EHFPaper.Statement.namingWConnected
  armPyramid : EHFPaper.Statement.armPyramid
  routeNaming : EHFPaper.Statement.routeNaming
  threeOnHole : EHFPaper.Statement.threeOnHole
  twoOnHole : EHFPaper.Statement.twoOnHole
  routesFirstVertices : EHFPaper.Statement.routesFirstVertices
  pathHole : EHFPaper.Statement.pathHole
  pathNeighbors : EHFPaper.Statement.pathNeighbors
  routePyramid : EHFPaper.Statement.routePyramid
  elementaryReverse : EHFPaper.Statement.elementaryReverse
  routeChanges : EHFPaper.Statement.routeChanges
  routeSeparated : EHFPaper.Statement.routeSeparated
  routeLost : EHFPaper.Statement.routeLost
  routeSwitch : EHFPaper.Statement.routeSwitch
  routePair : EHFPaper.Statement.routePair
  routeUniform : EHFPaper.Statement.routeUniform
  routeFirst : EHFPaper.Statement.routeFirst
  routeLoss : EHFPaper.Statement.routeLoss
  routeEnd : EHFPaper.Statement.routeEnd
  routeDouble : EHFPaper.Statement.routeDouble
  zoneFacts : EHFPaper.Statement.zoneFacts
  routeBoundary : EHFPaper.Statement.routeBoundary
  routeCut : EHFPaper.Statement.routeCut
  routeCutComponents : EHFPaper.Statement.routeCutComponents
  centres : EHFPaper.Statement.centres
  pyramidSeparation : EHFPaper.Statement.pyramidSeparation
  fiveTerminals : EHFPaper.Statement.fiveTerminals
  segmentSeparation : EHFPaper.Statement.segmentSeparation
  betaComponent : EHFPaper.Statement.betaComponent
  localhit : EHFPaper.Statement.localhit
  endpointcover : EHFPaper.Statement.endpointcover
  atomintercept : EHFPaper.Statement.atomintercept
  bagNeighborsClique : EHFPaper.Statement.bagNeighborsClique
  localsupport : EHFPaper.Statement.localsupport
  inZFamilyIff : EHFPaper.Statement.inZFamilyIff
  traceBramble : EHFPaper.Statement.traceBramble
  localnesting : EHFPaper.Statement.localnesting
  globalHitRestated : EHFPaper.Statement.globalHitRestated
  tdFactsA : EHFPaper.Statement.tdFactsA
  tdFactsB : EHFPaper.Statement.tdFactsB
  tdFactsC : EHFPaper.Statement.tdFactsC
  tdFacts : EHFPaper.Statement.tdFacts
  atomBagNeighbors : EHFPaper.Statement.atomBagNeighbors
  atomBagAdhesion : EHFPaper.Statement.atomBagAdhesion
  cited_cliquePasting : EHFPaper.Cited.cliquePasting
  cited_atomDecomposition : EHFPaper.Cited.atomDecomposition
  cited_pastedFromAtoms : EHFPaper.Cited.pastedFromAtoms
  cited_chordalCliqueTree : EHFPaper.Cited.chordalCliqueTree
  shortestCycleEvenHole : EHFPaper.Statement.shortestCycleEvenHole
  pathWithCenterHole : EHFPaper.Statement.pathWithCenterHole
  weightedExchangeShortfall : EHFPaper.Statement.weightedExchangeShortfall
  cited_properWheelOnClass : EHFPaper.Cited.properWheelOnClass
  maxWeightSpec : EHFPaper.Statement.maxWeightSpec
  starCutsetChar : EHFPaper.Statement.starCutsetChar
  starCutsetExamples : EHFPaper.Statement.starCutsetExamples
  capChar : EHFPaper.Statement.capChar
  parityCap : EHFPaper.Statement.parityCap
  completeConventions : EHFPaper.Statement.completeConventions
  heavySeparatedWitness : EHFPaper.Statement.heavySeparatedWitness
  remarkBagsGeneral : EHFPaper.Statement.remarkBagsGeneral
  noUniformOrdering : EHFPaper.Statement.noUniformOrdering
  localhitCenter : EHFPaper.Statement.localhitCenter
  chosenOrdering : EHFPaper.Statement.chosenOrdering
  armSegmentEnd : EHFPaper.Statement.armSegmentEnd
  traceFamilyMono : EHFPaper.Statement.traceFamilyMono
  fiveSelected : EHFPaper.Statement.fiveSelected
  segmentPyramid : EHFPaper.Statement.segmentPyramid
  contactSubpath : EHFPaper.Statement.contactSubpath
  endpointsSuffice : EHFPaper.Statement.endpointsSuffice
  conflictSelf : EHFPaper.Statement.conflictSelf
  boundsAddUp : EHFPaper.Statement.boundsAddUp
  segmentPyramidFromTerminals : EHFPaper.Statement.segmentPyramidFromTerminals
  componentsAnticomplete : EHFPaper.Statement.componentsAnticomplete
  strongBrambleFacts : EHFPaper.Statement.strongBrambleFacts

/-- All formalized statements of `AllPaperStatements` hold. -/
theorem all_paper_statements : AllPaperStatements where
  cited_chudnovskySeymour := EHFPaper.chudnovskySeymour_holds
  cited_properWheel := EHFPaper.properWheel_holds
  cited_wagon := EHFPaper.wagon_holds
  cited_farber := EHFPaper.farber_holds
  mainTheorem := EHFPaper.mainTheorem_holds
  chordalEvenHoleFree := EHFPaper.chordalEvenHoleFree_holds
  oddCycle := EHFPaper.oddCycle_holds
  unionIndependentForest := EHFPaper.unionIndependentForest_holds
  starExample := EHFPaper.starExample_holds
  pathParity := EHFPaper.pathParity_holds
  heavyBramble := EHFPaper.heavyBramble_holds
  heavyHitIffBalanced := EHFPaper.heavyHitIffBalanced_holds
  noFourCycle := EHFPaper.noFourCycle_holds
  alphaEmpty := EHFPaper.alphaEmpty_holds
  inducedEvenHoleFree := EHFPaper.inducedEvenHoleFree_holds
  hubInduced := EHFPaper.hubInduced_holds
  hubFreeInduced := EHFPaper.hubFreeInduced_holds
  atomConnected := EHFPaper.atomConnected_holds
  unionBoundary := EHFPaper.unionBoundary_holds
  emptyUnion := EHFPaper.emptyUnion_holds
  exampleEvenHoleFree := EHFPaper.exampleEvenHoleFree_holds
  exampleCycleVertices := EHFPaper.exampleCycleVertices_holds
  exampleCenter := EHFPaper.exampleCenter_holds
  exampleChoice := EHFPaper.exampleChoice_holds
  exampleSets := EHFPaper.exampleSets_holds
  exampleDeletion := EHFPaper.exampleDeletion_holds
  exampleHub := EHFPaper.exampleHub_holds
  constants := EHFPaper.constants_holds
  chosenBlockSmall := EHFPaper.chosenBlockSmall_holds
  childrenPartition := EHFPaper.childrenPartition_holds
  uniqueParent := EHFPaper.uniqueParent_holds
  remarkTreeDecomposition := EHFPaper.remarkTreeDecomposition_holds
  remarkLaterEndpoint := EHFPaper.remarkLaterEndpoint_holds
  remarkBags := EHFPaper.remarkBags_holds
  avoidIff := EHFPaper.avoidIff_holds
  leafTable := EHFPaper.leafTable_holds
  emptyUnionIff := EHFPaper.emptyUnionIff_holds
  replaceEndpoint := EHFPaper.replaceEndpoint_holds
  safe := EHFPaper.safe_holds
  treeExample := EHFPaper.treeExample_holds
  coveredEquiv := EHFPaper.coveredEquiv_holds
  host := EHFPaper.host_holds
  wheelParityA := EHFPaper.wheelParityA_holds
  wheelParityB := EHFPaper.wheelParityB_holds
  wheel := EHFPaper.wheel_holds
  noHub := EHFPaper.noHub_holds
  noHubSubset := EHFPaper.noHubSubset_holds
  chosenHubFree := EHFPaper.chosenHubFree_holds
  pool := EHFPaper.pool_holds
  cliqueCover := EHFPaper.cliqueCover_holds
  globalHit := EHFPaper.globalHit_holds
  balanced := EHFPaper.balanced_holds
  order := EHFPaper.order_holds
  projectionLemma := EHFPaper.projectionLemma_holds
  score := EHFPaper.score_holds
  rootFamily := EHFPaper.rootFamily_holds
  result := EHFPaper.result_holds
  tablesCorrect := EHFPaper.tablesCorrect_holds
  correct := EHFPaper.correct_holds
  loopInvariant := EHFPaper.loopInvariant_holds
  stepPreserves := EHFPaper.stepPreserves_holds
  loopPostcondition := EHFPaper.loopPostcondition_holds
  stepProgress := EHFPaper.stepProgress_holds
  pairCount := EHFPaper.pairCount_holds
  poolStages := EHFPaper.poolStages_holds
  subfamilyCount := EHFPaper.subfamilyCount_holds
  balanceTest := EHFPaper.balanceTest_holds
  keyCount := EHFPaper.keyCount_holds
  keyCountGlobal := EHFPaper.keyCountGlobal_holds
  pairCountIn := EHFPaper.pairCountIn_holds
  subtreeComponent := EHFPaper.subtreeComponent_holds
  archive := EHFPaper.archive_holds
  forestSize := EHFPaper.forestSize_holds
  unionAvoidsPair := EHFPaper.unionAvoidsPair_holds
  chosenPairExists := EHFPaper.chosenPairExists_holds
  coveredOrSmaller := EHFPaper.coveredOrSmaller_holds
  initialBoundary := EHFPaper.initialBoundary_holds
  freshBound := EHFPaper.freshBound_holds
  searchCount := EHFPaper.searchCount_holds
  prefixKeyCount := EHFPaper.prefixKeyCount_holds
  subtreeDescendants := EHFPaper.subtreeDescendants_holds
  externalChoices := EHFPaper.externalChoices_holds
  emptyClique := EHFPaper.emptyClique_holds
  emptyUnionStep := EHFPaper.emptyUnionStep_holds
  exampleHoles := EHFPaper.exampleHoles_holds
  exampleComponents := EHFPaper.exampleComponents_holds
  exampleStep := EHFPaper.exampleStep_holds
  properWheelInduced := EHFPaper.properWheelInduced_holds
  loadedPyramidInduced := EHFPaper.loadedPyramidInduced_holds
  loadedPyramidInducedBoth := EHFPaper.loadedPyramidInducedBoth_holds
  childIntact := EHFPaper.childIntact_holds
  remarkPath := EHFPaper.remarkPath_holds
  remarkRestriction := EHFPaper.remarkRestriction_holds
  cancel := EHFPaper.cancel_holds
  exchange := EHFPaper.exchange_holds
  poolStep := EHFPaper.poolStep_holds
  twoChoices := EHFPaper.twoChoices_holds
  kPositive := EHFPaper.kPositive_holds
  weightedExchangeFails := EHFPaper.weightedExchangeFails_holds
  familyNonMaximal := EHFPaper.familyNonMaximal_holds
  componentMaximum := EHFPaper.componentMaximum_holds
  noLossWitness := EHFPaper.noLossWitness_holds
  strictExchange := EHFPaper.strictExchange_holds
  boundaryIndependentSmall := EHFPaper.boundaryIndependentSmall_holds
  chooseLePow := EHFPaper.chooseLePow_holds
  independentSubsetCount := EHFPaper.independentSubsetCount_holds
  prismNearPrism := EHFPaper.prismNearPrism_holds
  noPrism := EHFPaper.noPrism_holds
  subpathIsPath := EHFPaper.subpathIsPath_holds
  unitWeights := EHFPaper.unitWeights_holds
  treeIndependenceBound := EHFPaper.treeIndependenceBound_holds
  cited_connector := EHFPaper.connector_holds
  cited_motzkinStraus := EHFPaper.motzkinStraus_holds
  routes := EHFPaper.routes_holds
  routesRemark := EHFPaper.routesRemark_holds
  namingWConnected := EHFPaper.namingWConnected_holds
  armPyramid := EHFPaper.armPyramid_holds
  routeNaming := EHFPaper.routeNaming_holds
  threeOnHole := EHFPaper.threeOnHole_holds
  twoOnHole := EHFPaper.twoOnHole_holds
  routesFirstVertices := EHFPaper.routesFirstVertices_holds
  pathHole := EHFPaper.pathHole_holds
  pathNeighbors := EHFPaper.pathNeighbors_holds
  routePyramid := EHFPaper.routePyramid_holds
  elementaryReverse := EHFPaper.elementaryReverse_holds
  routeChanges := EHFPaper.routeChanges_holds
  routeSeparated := EHFPaper.routeSeparated_holds
  routeLost := EHFPaper.routeLost_holds
  routeSwitch := EHFPaper.routeSwitch_holds
  routePair := EHFPaper.routePair_holds
  routeUniform := EHFPaper.routeUniform_holds
  routeFirst := EHFPaper.routeFirst_holds
  routeLoss := EHFPaper.routeLoss_holds
  routeEnd := EHFPaper.routeEnd_holds
  routeDouble := EHFPaper.routeDouble_holds
  zoneFacts := EHFPaper.zoneFacts_holds
  routeBoundary := EHFPaper.routeBoundary_holds
  routeCut := EHFPaper.routeCut_holds
  routeCutComponents := EHFPaper.routeCutComponents_holds
  centres := EHFPaper.centres_holds
  pyramidSeparation := EHFPaper.pyramidSeparation_holds
  fiveTerminals := EHFPaper.fiveTerminals_holds
  segmentSeparation := EHFPaper.segmentSeparation_holds
  betaComponent := EHFPaper.betaComponent_holds
  localhit := EHFPaper.localhit_holds
  endpointcover := EHFPaper.endpointcover_holds
  atomintercept := EHFPaper.atomintercept_holds
  bagNeighborsClique := EHFPaper.Sec6.bagNeighborsClique_holds
  localsupport := EHFPaper.localsupport_holds
  inZFamilyIff := EHFPaper.inZFamilyIff_holds
  traceBramble := EHFPaper.traceBramble_holds
  localnesting := EHFPaper.localnesting_holds
  globalHitRestated := EHFPaper.globalHitRestated_holds
  tdFactsA := EHFPaper.tdFactsA_holds
  tdFactsB := EHFPaper.tdFactsB_holds
  tdFactsC := EHFPaper.tdFactsC_holds
  tdFacts := EHFPaper.tdFacts_holds
  atomBagNeighbors := EHFPaper.atomBagNeighbors_holds
  atomBagAdhesion := EHFPaper.atomBagAdhesion_holds
  cited_cliquePasting := EHFPaper.cliquePasting_holds
  cited_atomDecomposition := EHFPaper.atomDecomposition_holds
  cited_pastedFromAtoms := EHFPaper.pastedFromAtoms_holds
  cited_chordalCliqueTree := EHFPaper.chordalCliqueTree_holds
  shortestCycleEvenHole := EHFPaper.shortestCycleEvenHole_holds
  pathWithCenterHole := EHFPaper.pathWithCenterHole_holds
  weightedExchangeShortfall := EHFPaper.weightedExchangeShortfall_holds
  cited_properWheelOnClass := EHFPaper.properWheelOnClass_holds
  maxWeightSpec := EHFPaper.maxWeightSpec_holds
  starCutsetChar := EHFPaper.starCutsetChar_holds
  starCutsetExamples := EHFPaper.starCutsetExamples_holds
  capChar := EHFPaper.capChar_holds
  parityCap := EHFPaper.parityCap_holds
  completeConventions := EHFPaper.completeConventions_holds
  heavySeparatedWitness := EHFPaper.heavySeparatedWitness_holds
  remarkBagsGeneral := EHFPaper.remarkBagsGeneral_holds
  noUniformOrdering := EHFPaper.noUniformOrdering_holds
  localhitCenter := EHFPaper.localhitCenter_holds
  chosenOrdering := EHFPaper.chosenOrdering_holds
  armSegmentEnd := EHFPaper.armSegmentEnd_holds
  traceFamilyMono := EHFPaper.traceFamilyMono_holds
  fiveSelected := EHFPaper.fiveSelected_holds
  segmentPyramid := EHFPaper.segmentPyramid_holds
  contactSubpath := EHFPaper.contactSubpath_holds
  endpointsSuffice := EHFPaper.endpointsSuffice_holds
  conflictSelf := EHFPaper.conflictSelf_holds
  boundsAddUp := EHFPaper.boundsAddUp_holds
  segmentPyramidFromTerminals := EHFPaper.segmentPyramidFromTerminals_holds
  componentsAnticomplete := EHFPaper.componentsAnticomplete_holds
  strongBrambleFacts := EHFPaper.strongBrambleFacts_holds

end EHFPaper
