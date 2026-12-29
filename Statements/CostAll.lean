import Statements.CostBag
import Statements.CostBagB
import Statements.CostCount
import Statements.CostCountB
import Statements.CostMain
import Statements.CostOps
import Statements.CostOrderStep
import Statements.CostStatements
import Statements.CostTabD
import Statements.CostTabE
import Statements.CostTabFinal
import Statements.CostTabProps
import Statements.CostTabPropsB

/-!
# All statements of sec:time in one theorem

`AllCostStatements` has one field for every proposition of `CostStatements` (namespace
`EHFPaper.CostStatement`), of `CostTabProps` (namespace `EHFPaper.CostStatementB`) and for
`roundRecompute` and `searchCalls` of `CostOrderStep`, and of every further `Cost*` module with
propositions in these two namespaces; `all_cost_statements` fills every field with the theorem
that proves it. The operation counts are counts of steps of the program (`Eval` of `CostLang`);
their conversion to the paper's operations (paper.tex 1725-1729) is stated in `CostOps`.

| Field | File | Statement (start of its docstring) | Proved in |
|---|---|---|---|
| `unionSearch` | CostStatements | paper.tex 1749-1751: one graph search finds the union of the components of `G[S] - N[x]` that … | CostMain |
| `pairChoice` | CostStatements | paper.tex 1735-1755: the pair `(x, r)` minimizing `(\|U(x,r)\|, x, r)` is chosen in `O(n^4)` … | CostMain |
| `familyVertex` | CostStatements | paper.tex 1776-1785: processing one vertex `v` after the vertices `ys` takes `O(n^5)` operations … | CostMain |
| `familySize` | CostStatements | paper.tex 1776 and lem:pool (1456), the count: after `s` vertices the family has at most … | CostMain |
| `family` | CostStatements | paper.tex 1790: the family `C(J)` is constructed in `O(n^6)` operations; the result lists … | CostMain |
| `separatorSearch` | CostStatements | paper.tex 1790 and 1797-1820 (and the search of 955-958): one search, including the construction … | CostMain |
| `ordering` | CostStatements | paper.tex 1766 and 1826-1828 (procedure of 974-986): the ordering procedure on `H = G[U]` takes … | CostMain |
| `orderingFailureExclusive` | CostStatements | A failing run and a successful run of the ordering procedure exclude each other … | CostMain |
| `forest` | CostStatements | paper.tex 1836 (forest of 999-1007): from an ordering `ord` of the vertices of `U`, the sets … | CostTabFinal |
| `lookup` | CostStatements | paper.tex 1877-1886: a search for a list `P` in a table (function 291) compares `P` with the … | CostTabFinal |
| `tablePasses` | CostStatements | paper.tex 1899-1910 (dynamic program of 1068-1086): for an ordering `ord` of `U` without … | CostTabFinal |
| `stepsDominated` | CostStatements | paper.tex 1937: for `n ≥ 1`, the bounds of the first two steps and of the forest are at most a … | CostMain |
| `iteration` | CostStatements | paper.tex 1937 and 1691-1693 (iteration of 835-847): on an even-hole-free graph, one iteration … | CostMain |
| `deletionCount` | CostStatements | paper.tex 1931 and prop:correct (b): for `n ≥ 1` the algorithm makes at most `n - 1` deletions … | CostMain |
| `mainTheorem` | CostStatements | thm:main (paper.tex 277-280, 1913-1945) with the bound of 554 and 1941: there is a constant `c` … | CostMain |
| `emptyInput` | CostStatements | paper.tex 1924 and 1707: with no vertex the algorithm stops at once with the empty set, after a … | CostMain |
| `polynomialTime` | CostStatements | paper.tex 271 and thm:main: the running time is polynomial in the number `n` of vertices: one … | CostMain |
| `degree` | CostStatements | eq:constants (paper.tex 939-942) and paper.tex 3639: `K = 23 (c(29) + c(2)) = 10074`, … | CostMain |
| `countingClaims` | CostStatements | The counting claims of sec:time that are not operation counts, as stated in `PaperStatements`: … | CostMain |
| `programFacts` | CostStatements | The program is a finite table, and its evaluation is deterministic: the facts that make "the … | CostMain |
| `setComparison` | CostStatements | paper.tex 1785: comparing two lists (function 15) decides whether they are equal as lists in … | CostMain |
| `lexComparison` | CostStatements | paper.tex 1819-1820: comparing two lists lexicographically, a proper prefix first (function 31), … | CostMain |
| `candidateComponents` | CostStatements | paper.tex 1803: for one subfamily, the union `Z` of its at most `K` members (function 30), the … | CostMain |
| `subsetTest` | CostStatements | paper.tex 1808-1811: the search for an independent set of `K + 1` vertices in a list `xs` … | CostMain |
| `balancedSearchTime` | CostStatements | lem:balanced (paper.tex 1513-1516; operation counts 1772-1820), the time part, with no … | CostMain |
| `orderTime` | CostStatements | thm:order (paper.tex 1546-1548; operation counts 1766 and 1826-1828), the time part, with no … | CostMain |
| `loopDecomposition` | CostStatements | paper.tex 1931: on an even-hole-free graph with `n ≥ 1` vertices, the execution of the algorithm … | CostMain |
| `mainLoopBody` | CostStatements | The body of the main loop (function 60), paper.tex 835-847 and 1931-1941: on an even-hole-free … | CostMain |
| `entryBodies` | CostStatements | The entries of the program are the bodies that the statements name: `prog f` is the named body … | CostMain |
| `countingClaimsMore` | CostStatements | Further counting claims of `PaperStatements` used by sec:time: processing a vertex adds at most … | CostMain |
| `subsetStep` | CostStatements | paper.tex 1811, the bound per test: there is a constant `c`, depending on `K` only, such that … | CostMain |
| `candidateTest` | CostStatements | paper.tex 1803-1811, the test of one candidate as the program executes it (function 28): for a … | CostMain |
| `candidateEvaluations` | CostStatements | paper.tex 1797, aggregate form: the result of the search (function 35, as the function `sepL`) … | CostMain |
| `orderingSearches` | CostStatements | paper.tex 1766: a successful run of the ordering procedure on `H = G[U]` makes at most `\|U\|` … | CostMain |
| `degreeInBounds` | CostStatements | paper.tex 3639-3644: the degree of the bound `n^3 (n+1)^(2L)` is `2L + 3` for every `L`; with … | CostMain |
| `eventCounts` | CostStatements | The event list of a run is well defined: the runs with events are the runs of `Run`; value, … | CostCount |
| `searchAdjacency` | CostStatements | paper.tex 1749-1751, aggregate form, the adjacency tests of the graph search: every run of … | CostCount |
| `candidateCalls` | CostStatements | paper.tex 1797, aggregate form: in every run of the search for a balanced separator … | CostCount |
| `minimumComparisons` | CostStatements | paper.tex 1819-1820, aggregate form: for every complete choice `s`, its union passes the test of … | CostCount |
| `fixedOrder` | CostStatements | paper.tex 1725: the lists of the program. `sortSet S` lists the set `S` in the fixed order, … | CostCount |
| `projectionStep` | CostTabProps | paper.tex 1877 with Eq. (5) (1063-1066): for a child `u` of `v`, function 211 forms the set … | CostTabD |
| `tableInvariant` | CostTabProps | paper.tex 1883-1886 (and 1068-1080): under the table hypothesis, the first pass (function 215) … | CostTabD |
| `generationSearch` | CostTabProps | paper.tex 1883-1884: one search of the generation procedure (function 212): a list `cand` of at … | CostTabD |
| `searchesPerEdge` | CostTabProps | paper.tex 1872 and 1899, the arithmetic count: if `α(B_v) ≤ L`, the number of pairs `(P, E)` … | CostTabD |
| `edgeGeneration` | CostTabProps | paper.tex 1867-1899, first pass along one edge `v u` of the forest (function 213), aggregate … | CostTabD |
| `initAndChoices` | CostTabProps | paper.tex 1908: three bounds behind the paper's `O(n^2 (n+1)^L)` total for initializing the … | CostTabD |
| `forestValues` | CostTabProps | paper.tex 1836 and 1069 (the values used in `tableInvariant`): functions 203 and 204 return the … | CostTabD |
| `edgeFirstPass` | CostTabProps | paper.tex 1872-1884 and 1899, first pass, one edge `v u` of the forest (function 213), under the … | CostTabD |
| `edgeSecondPass` | CostTabProps | paper.tex 1872-1886, 1899 and 1908, second pass at one vertex `v` (function 219 with the table … | CostTabD |
| `passesSplit` | CostTabProps | paper.tex 1836 and 1899-1910, the total of function 290 split as in the text: under the table … | CostTabD |
| `accumulatorBound` | CostTabProps | paper.tex 1883-1886, the accumulator during the generation of the family of a child `u` of `v` … | CostTabD |
| `firstPassSearches` | CostTabProps | paper.tex 1899, first pass, as a count of calls (events of `CostTrace`): while function 213 … | CostTabD |
| `secondPassSearches` | CostTabProps | paper.tex 1899, second pass, aggregate count of calls: while function 219 computes the rows of … | CostTabD |
| `searchComparisons` | CostTabProps | paper.tex 3642 (and 1883-1886): one search in the table at a vertex `v` (function 291) compares … | CostTabD |
| `roundRecompute` | CostOrderStep | paper.tex 1826: for a component `C ⊆ U` and a vertex `v`, with `u = \|U\|`: (1) functions 21 and … | CostOrderStep |
| `searchCalls` | CostOrderStep | paper.tex 1766, aggregate form: in every run of the ordering procedure (function 307) on the … | CostOrderStep |
| `bagEnumeration` | CostBag | paper.tex 323-324: enumerating the independent subsets of a bag by trying all subsets of at most … | CostBag |
| `bagEnumerationLog` | CostBag | paper.tex 329: with a logarithmic bound on `b` this argument gives only a quasipolynomial bound. … | CostBag |
| `bagTrialArguments` | CostBagB | paper.tex 323-324: the subsets that the enumeration hands to its independence test are exactly … | CostBagB |
| `dataEvents` | CostCountB | paper.tex 1725-1729, support for 1749-1751 and 1819-1820: the runs with data (`EvalD`) are the … | CostCountB |
| `searchVertexScans` | CostCountB | paper.tex 1749-1751: in every run of function 6 on `S` (fixed order), `x`, `r`, the scans of the … | CostCountB |
| `candidateMinimumInvariant` | CostCountB | paper.tex 1819-1820: in every run of function 35 on `J` (fixed order) and `Bl`, with the choices … | CostCountB |
| `searchCallsByRound` | CostCountB | paper.tex 1766: in every run of function 307 on `U` (fixed order), the subsequence of searches … | CostCountB |
| `componentListsUse` | CostCountB | paper.tex 1725 with 975, 984, 1005-1007 and 1836: the uses of the component lists of function 21. … | CostCountB |
| `opsAgree` | CostOps | paper.tex 1725-1729: the operation count is a count of the same runs. The charge per construct … | CostOps |
| `opsOfSteps` | CostOps | paper.tex 1725-1729 (with the charges of `EvalO`, the paper's operations): for every program … | CostOps |
| `opsMainTheorem` | CostOps | thm:main (paper.tex 277-280; bound 1937-1941) in the paper's operations: there is `c` such that … | CostOps |
| `opsPolynomialTime` | CostOps | paper.tex 271 and thm:main in the paper's operations: one polynomial bounds the number of … | CostOps |
| `opsBalancedSearch` | CostOps | lem:balanced (paper.tex 1513-1516; counts 1772-1820), the time part in the paper's operations … | CostOps |
| `opsOrderTime` | CostOps | thm:order (paper.tex 1546-1548; counts 1766 and 1826-1828), the time part in the paper's … | CostOps |
| `opsBagEnumeration` | CostOps | paper.tex 323-324 in the paper's operations (charges of `EvalO`, modelling paper.tex 1725-1729; … | CostOps |
| `generationComparisons` | CostTabPropsB | paper.tex 1883-1886 and 3642, each search of the generation procedure: for an ordering `ord` of … | CostTabE |
| `secondPassSearchesPerChild` | CostTabPropsB | paper.tex 1899, second pass, per edge of the forest: for an ordering `ord` of `U` without … | CostTabE |
-/

namespace EHFPaper

/-- Every formalized statement of the operation count of sec:time listed below (in program
steps): one field per proposition. -/
structure AllCostStatements : Prop where
  unionSearch : EHFPaper.CostStatement.unionSearch
  pairChoice : EHFPaper.CostStatement.pairChoice
  familyVertex : EHFPaper.CostStatement.familyVertex
  familySize : EHFPaper.CostStatement.familySize
  family : EHFPaper.CostStatement.family
  separatorSearch : EHFPaper.CostStatement.separatorSearch
  ordering : EHFPaper.CostStatement.ordering
  orderingFailureExclusive : EHFPaper.CostStatement.orderingFailureExclusive
  forest : EHFPaper.CostStatement.forest
  lookup : EHFPaper.CostStatement.lookup
  tablePasses : EHFPaper.CostStatement.tablePasses
  stepsDominated : EHFPaper.CostStatement.stepsDominated
  iteration : EHFPaper.CostStatement.iteration
  deletionCount : EHFPaper.CostStatement.deletionCount
  mainTheorem : EHFPaper.CostStatement.mainTheorem
  emptyInput : EHFPaper.CostStatement.emptyInput
  polynomialTime : EHFPaper.CostStatement.polynomialTime
  degree : EHFPaper.CostStatement.degree
  countingClaims : EHFPaper.CostStatement.countingClaims
  programFacts : EHFPaper.CostStatement.programFacts
  setComparison : EHFPaper.CostStatement.setComparison
  lexComparison : EHFPaper.CostStatement.lexComparison
  candidateComponents : EHFPaper.CostStatement.candidateComponents
  subsetTest : EHFPaper.CostStatement.subsetTest
  balancedSearchTime : EHFPaper.CostStatement.balancedSearchTime
  orderTime : EHFPaper.CostStatement.orderTime
  loopDecomposition : EHFPaper.CostStatement.loopDecomposition
  mainLoopBody : EHFPaper.CostStatement.mainLoopBody
  entryBodies : EHFPaper.CostStatement.entryBodies
  countingClaimsMore : EHFPaper.CostStatement.countingClaimsMore
  subsetStep : EHFPaper.CostStatement.subsetStep
  candidateTest : EHFPaper.CostStatement.candidateTest
  candidateEvaluations : EHFPaper.CostStatement.candidateEvaluations
  orderingSearches : EHFPaper.CostStatement.orderingSearches
  degreeInBounds : EHFPaper.CostStatement.degreeInBounds
  eventCounts : EHFPaper.CostStatement.eventCounts
  searchAdjacency : EHFPaper.CostStatement.searchAdjacency
  candidateCalls : EHFPaper.CostStatement.candidateCalls
  minimumComparisons : EHFPaper.CostStatement.minimumComparisons
  fixedOrder : EHFPaper.CostStatement.fixedOrder
  projectionStep : EHFPaper.CostStatementB.projectionStep
  tableInvariant : EHFPaper.CostStatementB.tableInvariant
  generationSearch : EHFPaper.CostStatementB.generationSearch
  searchesPerEdge : EHFPaper.CostStatementB.searchesPerEdge
  edgeGeneration : EHFPaper.CostStatementB.edgeGeneration
  initAndChoices : EHFPaper.CostStatementB.initAndChoices
  forestValues : EHFPaper.CostStatementB.forestValues
  edgeFirstPass : EHFPaper.CostStatementB.edgeFirstPass
  edgeSecondPass : EHFPaper.CostStatementB.edgeSecondPass
  passesSplit : EHFPaper.CostStatementB.passesSplit
  accumulatorBound : EHFPaper.CostStatementB.accumulatorBound
  firstPassSearches : EHFPaper.CostStatementB.firstPassSearches
  secondPassSearches : EHFPaper.CostStatementB.secondPassSearches
  searchComparisons : EHFPaper.CostStatementB.searchComparisons
  roundRecompute : EHFPaper.Lang.roundRecompute
  searchCalls : EHFPaper.Lang.searchCalls
  bagEnumeration : EHFPaper.CostStatement.bagEnumeration
  bagEnumerationLog : EHFPaper.CostStatement.bagEnumerationLog
  bagTrialArguments : EHFPaper.CostStatement.bagTrialArguments
  dataEvents : EHFPaper.CostStatement.dataEvents
  searchVertexScans : EHFPaper.CostStatement.searchVertexScans
  candidateMinimumInvariant : EHFPaper.CostStatement.candidateMinimumInvariant
  searchCallsByRound : EHFPaper.CostStatement.searchCallsByRound
  componentListsUse : EHFPaper.CostStatement.componentListsUse
  opsAgree : EHFPaper.CostStatement.opsAgree
  opsOfSteps : EHFPaper.CostStatement.opsOfSteps
  opsMainTheorem : EHFPaper.CostStatement.opsMainTheorem
  opsPolynomialTime : EHFPaper.CostStatement.opsPolynomialTime
  opsBalancedSearch : EHFPaper.CostStatement.opsBalancedSearch
  opsOrderTime : EHFPaper.CostStatement.opsOrderTime
  opsBagEnumeration : EHFPaper.CostStatement.opsBagEnumeration
  generationComparisons : EHFPaper.CostStatementB.generationComparisons
  secondPassSearchesPerChild : EHFPaper.CostStatementB.secondPassSearchesPerChild

/-- All formalized statements of `AllCostStatements` hold. -/
theorem all_cost_statements : AllCostStatements where
  unionSearch := EHFPaper.Lang.unionSearch_holds
  pairChoice := EHFPaper.Lang.pairChoice_holds
  familyVertex := EHFPaper.Lang.familyVertex_holds
  familySize := EHFPaper.Lang.familySize_holds
  family := EHFPaper.Lang.family_holds
  separatorSearch := EHFPaper.Lang.separatorSearch_holds
  ordering := EHFPaper.Lang.ordering_holds
  orderingFailureExclusive := EHFPaper.Lang.orderingFailureExclusive_holds
  forest := EHFPaper.Lang.forest_holds
  lookup := EHFPaper.Lang.lookup_holds
  tablePasses := EHFPaper.Lang.tablePasses_holds
  stepsDominated := EHFPaper.Lang.stepsDominated_holds
  iteration := EHFPaper.Lang.iteration_holds
  deletionCount := EHFPaper.Lang.deletionCount_holds
  mainTheorem := EHFPaper.Lang.mainTheorem_holds
  emptyInput := EHFPaper.Lang.emptyInput_holds
  polynomialTime := EHFPaper.Lang.polynomialTime_holds
  degree := EHFPaper.Lang.degree_holds
  countingClaims := EHFPaper.Lang.countingClaims_holds
  programFacts := EHFPaper.Lang.programFacts_holds
  setComparison := EHFPaper.Lang.setComparison_holds
  lexComparison := EHFPaper.Lang.lexComparison_holds
  candidateComponents := EHFPaper.Lang.candidateComponents_holds
  subsetTest := EHFPaper.Lang.subsetTest_holds
  balancedSearchTime := EHFPaper.Lang.balancedSearchTime_holds
  orderTime := EHFPaper.Lang.orderTime_holds
  loopDecomposition := EHFPaper.Lang.loopDecomposition_holds
  mainLoopBody := EHFPaper.Lang.mainLoopBody_holds
  entryBodies := EHFPaper.Lang.entryBodies_holds
  countingClaimsMore := EHFPaper.Lang.countingClaimsMore_holds
  subsetStep := EHFPaper.Lang.subsetStep_holds
  candidateTest := EHFPaper.Lang.candidateTest_holds
  candidateEvaluations := EHFPaper.Lang.candidateEvaluations_holds
  orderingSearches := EHFPaper.Lang.orderingSearches_holds
  degreeInBounds := EHFPaper.Lang.degreeInBounds_holds
  eventCounts := EHFPaper.Lang.eventCounts_holds
  searchAdjacency := EHFPaper.Lang.searchAdjacency_holds
  candidateCalls := EHFPaper.Lang.candidateCalls_holds
  minimumComparisons := EHFPaper.Lang.minimumComparisons_holds
  fixedOrder := EHFPaper.Lang.fixedOrder_holds
  projectionStep := EHFPaper.Lang.projectionStep_holds
  tableInvariant := EHFPaper.Lang.tableInvariant_holds
  generationSearch := EHFPaper.Lang.generationSearch_holds
  searchesPerEdge := EHFPaper.Lang.searchesPerEdge_holds
  edgeGeneration := EHFPaper.Lang.edgeGeneration_holds
  initAndChoices := EHFPaper.Lang.initAndChoices_holds
  forestValues := EHFPaper.Lang.forestValues_holds
  edgeFirstPass := EHFPaper.Lang.edgeFirstPass_holds
  edgeSecondPass := EHFPaper.Lang.edgeSecondPass_holds
  passesSplit := EHFPaper.Lang.passesSplit_holds
  accumulatorBound := EHFPaper.Lang.accumulatorBound_holds
  firstPassSearches := EHFPaper.Lang.firstPassSearches_holds
  secondPassSearches := EHFPaper.Lang.secondPassSearches_holds
  searchComparisons := EHFPaper.Lang.searchComparisons_holds
  roundRecompute := EHFPaper.Lang.roundRecompute_holds
  searchCalls := EHFPaper.Lang.searchCalls_holds
  bagEnumeration := EHFPaper.CostBag.bagEnumeration_holds
  bagEnumerationLog := EHFPaper.CostBag.bagEnumerationLog_holds
  bagTrialArguments := EHFPaper.CostBagB.bagTrialArguments_holds
  dataEvents := EHFPaper.CostCountB.dataEvents_holds
  searchVertexScans := EHFPaper.CostCountB.searchVertexScans_holds
  candidateMinimumInvariant := EHFPaper.CostCountB.candidateMinimumInvariant_holds
  searchCallsByRound := EHFPaper.CostCountB.searchCallsByRound_holds
  componentListsUse := EHFPaper.CostCountB.componentListsUse_holds
  opsAgree := EHFPaper.CostOps.opsAgree_holds
  opsOfSteps := EHFPaper.CostOps.opsOfSteps_holds
  opsMainTheorem := EHFPaper.CostOps.opsMainTheorem_holds
  opsPolynomialTime := EHFPaper.CostOps.opsPolynomialTime_holds
  opsBalancedSearch := EHFPaper.CostOps.opsBalancedSearch_holds
  opsOrderTime := EHFPaper.CostOps.opsOrderTime_holds
  opsBagEnumeration := EHFPaper.CostOps.opsBagEnumeration_holds
  generationComparisons := EHFPaper.Lang.generationComparisons_holds
  secondPassSearchesPerChild := EHFPaper.Lang.secondPassSearchesPerChild_holds

end EHFPaper
