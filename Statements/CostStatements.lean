import Statements.PaperStatements
import Statements.CostPick
import Statements.CostSepBound
import Statements.CostOrderMath
import Statements.CostForest
import Statements.CostFinite
import Statements.CostTrace
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The claims of sec:time (paper.tex 1714-1945; also 271, 530-554, 3639-3644) as statements

One `Prop` per claim, in namespace `EHFPaper.CostStatement`. No statement is proved in this
file. Conventions:

* Every operation count is a statement about the one program `prog` (`CostProg`) and the
  counted evaluation `Eval` (`CostLang`): `Run G e args v k` says that the body `e`, called
  with the arguments `args` on the oracle of `G`, returns `v` in exactly `k` steps. Value and
  number of steps are unique (`Eval.det`). The program is a finite table (`prog_finite`).
* `n` is the number of vertices of the graph `G` on which the procedure runs; the current
  vertex set of the main loop is a set `S` of vertices of `G`, passed as the list of its
  members in the fixed order (`sortSet S`). Integers of the program lie between 0 and `n`.
* A bound has the form `∃ c, ∀ graphs ..., steps ≤ c * (the bound of the paper)`: the constant
  depends on nothing but the program. Bounds are stated for `n ≥ 1`; `emptyInput` covers
  `n = 0`.
* Results are tied to the procedures of `PaperDefs`: `unionIn`, `IsChosenPair`,
  `cliqueFamilyOfList`, `cliqueFamily`, `search`, `ProcedureOrder`, `subtreeSet`, `children`,
  `tableAnswer`, `AlgorithmReturns`.
* Scope: statements that need no property of the graph quantify over all graphs; the table
  passes assume the bound on `α(B_v)` that thm:order gives; one iteration and the whole
  algorithm assume `EvenHoleFree G`.
* The algorithm is function 61 (`algBody`), which runs the main loop (function 60,
  `mainBody`) on the list of all vertices; its result is the one-member list of the final
  vertex list. One iteration is function 310 (`iterBody`). The tables are function 290
  (`tablesBody`), one search in a table is function 291 (`lookBody`). `entryBodies` states
  that `prog f` is the named body for every entry listed in it; the other function numbers
  used here are fixed by the definition of `prog`.
* Counts of single events (calls of one function by another, adjacency tests) are statements
  about the evaluation with events `EvalT` of `CostTrace` (`RunT`, `eventCounts` and the
  statements after it, at the end of the file).
* The number of steps bounds the operation count of the paper up to a constant factor of the
  program: at most `(2W + 6)` operations per step for a program and starting expression of width at
  most `W` (`opsOfSteps`, proved in `CostOps`). In the docstrings below, "`O(f)` operations" means
  `steps ≤ c * f` for a constant `c`; a bound written out in full is a bound on the number of steps.
-/

namespace EHFPaper.CostStatement

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang

/-- `Run G e args v k`: in the program of the algorithm, with the oracle of `G` and integers
between 0 and `n = |V(G)|`, the body `e` called with the arguments `args` returns `v` in `k`
steps. -/
abbrev Run {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Expr) (args : List (Val V (Fintype.card V))) (v : Val V (Fintype.card V)) (k : ℕ) :
    Prop :=
  Eval (Fintype.card V) (oracleOf G) prog (argsEnv args) e v k

/-- A table row as a value: the set `P` as a list, then the pair of the integer `f_v(P)` and
the flag "`P` is in `Q_v`". -/
def encRow {V : Type} {n : ℕ} (row : List V × Fin (n + 1) × Bool) : Val V n :=
  .pair (encL row.1) (.pair (.num row.2.1) (.bool row.2.2))

/-- A table as a value: the list of its rows. -/
def encRows {V : Type} {n : ℕ} : List (List V × Fin (n + 1) × Bool) → Val V n
  | [] => .nil
  | row :: t => .cons (encRow row) (encRows t)

/-- The result of a search in a table: the empty list, or the one-member list of the entry. -/
def encEntry {V : Type} {n : ℕ} : Option (Fin (n + 1) × Bool) → Val V n
  | none => .nil
  | some e => .cons (.pair (.num e.1) (.bool e.2)) .nil

/-! ## Choosing x and r (paper.tex 1735-1755) -/

/-- paper.tex 1749-1751: one graph search finds the union of the components of `G[S] - N[x]`
that contain a neighbor of `r` in `O(n^2)` operations. All graphs, all `S`, `x`, `r`. -/
def unionSearch : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x r : V), ∃ k,
      Run G unionBody [encL (sortSet S), Val.vtx x, Val.vtx r]
        (encL (sortSet (unionIn G S x r))) k ∧
      k ≤ c * Fintype.card V ^ 2

/-- paper.tex 1735-1755: the pair `(x, r)` minimizing `(|U(x,r)|, x, r)` is chosen in `O(n^4)`
operations; the procedure reports "no edge" exactly when the current graph has no edge. All
graphs, all `S`. -/
def pairChoice : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), 1 ≤ Fintype.card V → ∃ (res : Option (V × V)) (k : ℕ),
      Run G pickBody [encL (sortSet S)] (encPick res) k ∧
      k ≤ c * Fintype.card V ^ 4 ∧
      (∀ x r, res = some (x, r) → IsChosenPair G S x r) ∧
      (res = none → ∀ x, x ∈ S → ∀ r, r ∈ S → ¬ G.Adj x r)

/-! ## The family of cliques (paper.tex 1766-1790) -/

/-- paper.tex 1776-1785: processing one vertex `v` after the vertices `ys` takes `O(n^5)`
operations when the current family has at most `(n+1)^2` members; it adds at most `|ys| + 1`
sets; and it turns a listing of the family for `ys` into a listing of the family for
`v :: ys`. All graphs. -/
def familyVertex : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (ys : List V) (F : List (List V)),
    ys.length ≤ Fintype.card V → F.length ≤ (Fintype.card V + 1) ^ 2 →
    (∀ C, C ∈ F → C.length ≤ ys.length) → ∃ (F' : List (List V)) (k : ℕ),
      Run G poolStepBody [Val.vtx v, encL ys, encLL F] (encLL F') k ∧
      k ≤ c * Fintype.card V ^ 5 ∧
      F'.length ≤ F.length + ys.length + 1 ∧
      (FamRep F ys (cliqueFamilyOfList G ys) →
        FamRep F' (v :: ys) (cliqueFamilyOfList G (v :: ys)))

/-- paper.tex 1776 and lem:pool (1456), the count: after `s` vertices the family has at most
`1 + s(s+1)/2`, hence at most `(s+1)^2`, members, for a list of `s` vertices without
repetition. All graphs (the count does not use that the members are cliques). -/
def familySize : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ys : List V), ys.Nodup →
      2 * (cliqueFamilyOfList G ys).card ≤ 2 + ys.length * (ys.length + 1) ∧
      (cliqueFamilyOfList G ys).card ≤ (ys.length + 1) ^ 2

/-- paper.tex 1790: the family `C(J)` is constructed in `O(n^6)` operations; the result lists
`cliqueFamily G J` without repetition. All graphs. -/
def family : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V), 1 ≤ Fintype.card V → ∃ (F : List (List V)) (k : ℕ),
      Run G famBody [encL (sortSet J)] (encLL F) k ∧
      k ≤ c * Fintype.card V ^ 6 ∧
      FamRep F (sortSet J) (cliqueFamily G J)

/-! ## The search for a balanced separator (paper.tex 1797-1820) -/

/-- paper.tex 1790 and 1797-1820 (and the search of 955-958): one search, including the construction
of `C(J)`, takes `O(n^6 + n^(K+1) (n+1)^(2K))` operations and returns the result of
`EHFPaper.search`: nothing when no candidate passes, and otherwise the passing union with the
lexicographically least increasing list. All graphs, all `B ⊆ J`. -/
def separatorSearch : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J B : Finset V), B ⊆ J → 1 ≤ Fintype.card V → ∃ k,
      Run G sepSearchBody [encL (sortSet J), encL (sortSet B)]
        (encO ((search G J B).map sortSet)) k ∧
      k ≤ c * (Fintype.card V ^ 6 +
        Fintype.card V ^ (paperK + 1) * (Fintype.card V + 1) ^ (2 * paperK))

/-! ## The ordering (paper.tex 1766, 1826-1828) -/

/-- paper.tex 1766 and 1826-1828 (procedure of 974-986): the ordering procedure on `H = G[U]`
takes `O(n^7 + n^(K+2) (n+1)^(2K))` operations, whether it succeeds or fails. On success the
result is an ordering produced by the procedure (`ProcedureOrder`). On failure the procedure
has a failing run (`OrderFails`: some vertices are appended, then a pair with an exhausted set
is met for which the search fails), and this run makes at most `|U|` searches, the failed one
included. All graphs, all `U`. -/
def ordering : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V), 1 ≤ Fintype.card V → ∃ (res : Option (List V)) (k : ℕ),
      Run G procBody [encL (sortSet U)] (encO res) k ∧
      k ≤ c * (Fintype.card V ^ 7 +
        Fintype.card V ^ (paperK + 2) * (Fintype.card V + 1) ^ (2 * paperK)) ∧
      (∀ ord, res = some ord → ProcedureOrder G U ord) ∧
      (res = none → ∃ pre s, OrderFails G U (queueWith (scanPieces G U) ∅) pre s ∧ s ≤ U.card)

/-- A failing run and a successful run of the ordering procedure exclude each other
(paper.tex 979-981). -/
def orderingFailureExclusive : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (pre : List V) (s : ℕ),
    OrderFails G U (queueWith (scanPieces G U) ∅) pre s → ∀ ord, ¬ ProcedureOrder G U ord

/-! ## The forest (paper.tex 1836) -/

/-- paper.tex 1836 (forest of 999-1007): from an ordering `ord` of the vertices of `U`, the sets
`D_v` and the children of every vertex are found in `O(n^3)` operations, and the roots in
`O(n^2)`. All graphs, every list `ord` of the vertices of `U` without repetition. -/
def forest : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U → 1 ≤ Fintype.card V →
      (∃ (F : List (V × List V × List V)) (k : ℕ),
        Run G forestBody [encL (sortSet U), encL ord] (encF F) k ∧
        ForestOf G U ord F ∧ k ≤ c * Fintype.card V ^ 3) ∧
      (∃ (rs : List V) (k : ℕ),
        Run G rootsBody [encL ord] (encL rs) k ∧ rs.Nodup ∧
        (∀ u, u ∈ rs ↔ u ∈ roots G U ord) ∧ k ≤ c * Fintype.card V ^ 2)

/-! ## The tables (paper.tex 1844-1910) -/

/-- paper.tex 1877-1886: a search for a list `P` in a table (function 291) compares `P` with
the lists of the rows; with lists of at most `n` vertices it takes at most `c (n+1) (rows+1)`
steps and returns `some` of the entry of the first row whose list equals `P`, or `none` if no
row has the list `P` (encoded by `encEntry`). This is list equality; it
is set equality for lists in the fixed order without repetition, which the rows of the tables
are (`CostStatementB.tableInvariant`). With at most `(n+1)^L` rows and `n ≥ 1` this is the
bound `O(n (n+1)^L)` of the text. All graphs. -/
def lookup : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List V) (rows : List (List V × Fin (Fintype.card V + 1) × Bool)),
    P.length ≤ Fintype.card V → (∀ row, row ∈ rows → row.1.length ≤ Fintype.card V) → ∃ k,
      Run G (prog 291) [encL P, encRows rows]
        (encEntry ((rows.find? (fun row => decide (row.1 = P))).map (fun row => row.2))) k ∧
      k ≤ c * (Fintype.card V + 1) * (rows.length + 1)

/-- paper.tex 1899-1910 (dynamic program of 1068-1086): for an ordering `ord` of `U` without
repetition such that `α(B_v) ≤ L` for every `v ∈ U` (the conclusion of thm:order), `A ⊆ U` and
`n ≥ 1`, generating the families, computing the tables and testing eq:result (function 290) take
`O(n^2 (n+1)^(2L))` operations, and the answer is `tableAnswer G U ord A`. All graphs with such an ordering. -/
def tablePasses : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U → A ⊆ U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) → 1 ≤ Fintype.card V →
      ∃ (b : Bool) (k : ℕ),
        Run G (prog 290) [encL (sortSet U), encL (sortSet A), encL ord] (Val.bool b) k ∧
        (b = true ↔ tableAnswer G U ord A) ∧
        k ≤ c * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL)

/-! ## One iteration and the whole algorithm (paper.tex 554, 1913-1945) -/

/-- paper.tex 1937: for `n ≥ 1`, the bounds of the first two steps and of the forest are at
most a constant times `n^2 (n+1)^(2L)`. -/
def stepsDominated : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
    n ^ 4 ≤ c * n ^ 2 * (n + 1) ^ (2 * paperL) ∧
    n ^ 7 + n ^ (paperK + 2) * (n + 1) ^ (2 * paperK) ≤ c * n ^ 2 * (n + 1) ^ (2 * paperL) ∧
    n ^ 3 ≤ c * n ^ 2 * (n + 1) ^ (2 * paperL)

/-- paper.tex 1937 and 1691-1693 (iteration of 835-847): on an even-hole-free graph, one iteration on
the current vertex set `S` (function 310) takes `O(n^2 (n+1)^(2L))` operations, the deletion
included, and never fails. It returns the empty list when `G[S]` has no edge. Otherwise, for the
chosen pair `(x, r)` and an ordering `ord` produced by the procedure on `U = U(x,r)`, it returns the
one-member list of the list of `S - x` if `tableAnswer` holds for `A = U ∩ N(r)`, and of `S - r` if
not: exactly one round of `MainLoop`. -/
def iteration : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → ∀ S : Finset V, 1 ≤ Fintype.card V → ∃ (res : Val V (Fintype.card V)) (k : ℕ),
      Run G iterBody [encL (sortSet S)] res k ∧
      k ≤ c * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL) ∧
      (((∀ x, x ∈ S → ∀ r, r ∈ S → ¬ G.Adj x r) ∧ res = Val.nil) ∨
        ∃ (x r : V) (ord : List V), IsChosenPair G S x r ∧
          ProcedureOrder G (unionIn G S x r) ord ∧
          ((tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) ∧
              res = Val.cons (encL (sortSet (S.erase x))) Val.nil) ∨
            (¬ tableAnswer G (unionIn G S x r) ord (unionIn G S x r ∩ nbhd G r) ∧
              res = Val.cons (encL (sortSet (S.erase r))) Val.nil)))

/-- paper.tex 1931 and prop:correct (b): for `n ≥ 1` the algorithm makes at most `n - 1`
deletions (and then one final test that finds no edge). All graphs on which it returns. -/
def deletionCount : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (I : Finset V), 1 ≤ Fintype.card V → AlgorithmReturns G k I →
      k ≤ Fintype.card V - 1

/-- thm:main (paper.tex 277-280, 1913-1945) with the bound of 554 and 1941: there is a constant
`c` such that on every even-hole-free graph with `n ≥ 1` vertices, the program (function 61),
started on the list of all vertices in the fixed order, returns in at most
`c n^3 (n+1)^(2L)` steps the one-member list `[sortSet I]` of a set `I` such that the main loop of Sec. 3.1
returns `I` after `k ≤ n - 1` deletions (`AlgorithmReturns`) and `I` is a maximum independent
set of the graph. Execution, run of the algorithm and optimality concern the same `I`. -/
def mainTheorem : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → 1 ≤ Fintype.card V → ∃ (I : Finset V) (k steps : ℕ),
      Run G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL (sortSet I)) Val.nil) steps ∧
      AlgorithmReturns G k I ∧ k ≤ Fintype.card V - 1 ∧
      IsMaximumIndependent G Finset.univ I ∧
      steps ≤ c * Fintype.card V ^ 3 * (Fintype.card V + 1) ^ (2 * paperL)

/-- paper.tex 1924 and 1707: with no vertex the algorithm stops at once with the empty set, after a
constant number of operations. -/
def emptyInput : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 0 → ∃ steps,
      Run G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL []) Val.nil) steps ∧ steps ≤ c

/-- paper.tex 271 and thm:main: the running time is polynomial in the number `n` of vertices:
one polynomial bounds the number of operations on every even-hole-free graph, the empty graph
included. -/
def polynomialTime : Prop :=
  ∃ p : Polynomial ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj], EvenHoleFree G → ∃ (I : Finset V) (steps : ℕ),
      Run G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL (sortSet I)) Val.nil) steps ∧
      IsMaximumIndependent G Finset.univ I ∧ steps ≤ p.eval (Fintype.card V)

/-- eq:constants (paper.tex 939-942) and paper.tex 3639: `K = 23 (c(29) + c(2)) = 10074`,
`L = 3K + 1 = 30223`, `2L + 3 = 60449`, and `n^3 (n+1)^(2L)` is the value at `n` of a
polynomial of degree 60449. -/
def degree : Prop :=
  paperK = 23 * (cFun 29 + cFun 2) ∧ paperK = 10074 ∧ paperL = 3 * paperK + 1 ∧ paperL = 30223 ∧
  2 * paperL + 3 = 60449 ∧
  ((Polynomial.X : Polynomial ℕ) ^ 3 * (Polynomial.X + 1) ^ (2 * paperL)).natDegree = 60449 ∧
  ∀ n : ℕ, ((Polynomial.X : Polynomial ℕ) ^ 3 * (Polynomial.X + 1) ^ (2 * paperL)).eval n =
    n ^ 3 * (n + 1) ^ (2 * paperL)

/-! ## The counting claims of sec:time -/

/-- The counting claims of sec:time that are not operation counts, as stated in
`PaperStatements`: at most `n(n-1)` ordered adjacent pairs (1742); the family size at every
stage (1776); at most `(n+1)^(2K)` subfamilies (1797); the test with `(K+1)`-subsets and their
number `n^(K+1)` (1808-1811); at most one search per appended vertex (1766); eq:key-count
(1844-1853); `D_v` is a component (1844); eq:archive (1858-1861); at most `n` forest edges and
sums at most `n` (1904-1905). -/
def countingClaims : Prop :=
  Statement.pairCount ∧ Statement.poolStages ∧ Statement.subfamilyCount ∧
  Statement.balanceTest ∧ Statement.searchCount ∧ Statement.keyCount ∧
  Statement.subtreeComponent ∧ Statement.archive ∧ Statement.forestSize

/-- The program is a finite table, and its evaluation is deterministic: the facts that make
"the number of operations of the algorithm on an input" well defined. -/
def programFacts : Prop :=
  (∀ f, 400 ≤ f → prog f = Expr.ret 0) ∧ (∃ A, ∀ f, (prog f).width ≤ A) ∧
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Expr) (args : List (Val V (Fintype.card V))) (v v' : Val V (Fintype.card V))
    (k k' : ℕ), Run G e args v k → Run G e args v' k' → v = v' ∧ k = k'

/-! ## Intermediate claims of sec:time -/

/-- paper.tex 1785: comparing two lists (function 15) decides whether they are equal as lists in
`O(n)` operations when the first has at most `n` members. For lists in the fixed order without
repetition (`sortSet`) this is the comparison of two sets. All graphs. -/
def setComparison : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (xs ys : List V), xs.length ≤ Fintype.card V → 1 ≤ Fintype.card V → ∃ k,
      Run G eqListBody [encL xs, encL ys] (Val.bool (decide (xs = ys))) k ∧
      k ≤ c * Fintype.card V

/-- paper.tex 1819-1820: comparing two lists lexicographically, a proper prefix first (function
31), takes `O(n)` operations when the second has at most `n` members. The search applies it to
increasing lists. All graphs. -/
def lexComparison : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (xs ys : List V), ys.length ≤ Fintype.card V → 1 ≤ Fintype.card V → ∃ (b : Bool) (k : ℕ),
      Run G lexLtBody [encL xs, encL ys] (Val.bool b) k ∧
      (b = true ↔ List.Lex (· < ·) xs ys) ∧
      k ≤ c * Fintype.card V

/-- paper.tex 1803: for one subfamily, the union `Z` of its at most `K` members (function 30),
the vertex set of `J - Z` (function 26) and the components of `J - Z` (function 21) are found
in `O(n^2)` operations each; the lists returned by function 21 are exactly the components.
All graphs. -/
def candidateComponents : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J Z : Finset V), 1 ≤ Fintype.card V →
      (∀ Cs : List (List V), Cs.length ≤ paperK → (∀ C, C ∈ Cs → C.length ≤ Fintype.card V) →
        ∃ k, Run G unionOfBody [encL (sortSet J), encLL Cs]
          (encL ((sortSet J).filter (fun v => decide (∃ C ∈ Cs, v ∈ C)))) k ∧
          k ≤ c * Fintype.card V ^ 2) ∧
      (∃ k, Run G keepNotBody [encL (sortSet J), encL (sortSet Z)] (encL (sortSet (J \ Z))) k ∧
        k ≤ c * Fintype.card V ^ 2) ∧
      (∃ (comps : List (List V)) (k : ℕ),
        Run G compsBody [encL (sortSet (J \ Z)), encL (sortSet (J \ Z))] (encLL comps) k ∧
        k ≤ c * Fintype.card V ^ 2 ∧
        ∀ R : Finset V, Piece G (J \ Z) R ↔ ∃ C, C ∈ comps ∧ C.toFinset = R)

/-- paper.tex 1808-1811: the search for an independent set of `K + 1` vertices in a list `xs`
without repetition (function 23) answers correctly and takes at most `c (|xs| + 1)^(K+1)`
evaluation steps in total (a bound on the total only). The constant depends on `K` only ("each test
takes constant time since K is fixed"); the constant per completed test, through the
per-vertex check, is `subsetStep`. Function 23 does not list the `(K+1)`-subsets one by one: it
takes or skips each vertex in turn, never takes a vertex that has a neighbor among the chosen
ones, and stops at the first independent set of `K + 1` vertices found. All graphs. -/
def subsetTest : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (xs : List V), xs.Nodup → ∃ (b : Bool) (k : ℕ),
      Run G hasIndepBody [encU (List.replicate (paperK + 1) ()), encL xs, encL []] (Val.bool b) k ∧
      (b = true ↔ ∃ I : Finset V, I ⊆ xs.toFinset ∧ I.card = paperK + 1 ∧ Independent G I) ∧
      k ≤ c * (xs.length + 1) ^ (paperK + 1)

/-- lem:balanced (paper.tex 1513-1516; operation counts 1772-1820), the time part, with no
restriction on the size: one search takes at most `c (n^6 + n^(K+1) (n+1)^(2K) + 1)` steps and
returns the result of `EHFPaper.search`. All graphs, all `B ⊆ J`, the empty graph included. -/
def balancedSearchTime : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J B : Finset V), B ⊆ J → ∃ k,
      Run G sepSearchBody [encL (sortSet J), encL (sortSet B)]
        (encO ((search G J B).map sortSet)) k ∧
      k ≤ c * (Fintype.card V ^ 6 +
        Fintype.card V ^ (paperK + 1) * (Fintype.card V + 1) ^ (2 * paperK) + 1)

/-- thm:order (paper.tex 1546-1548; operation counts 1766 and 1826-1828), the time part, with no
restriction on the size: the ordering procedure takes at most `c (n^7 + n^(K+2) (n+1)^(2K) + 1)`
steps, on success and on failure. All graphs, all `U`, the empty graph included. -/
def orderTime : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V), ∃ (res : Option (List V)) (k : ℕ),
      Run G procBody [encL (sortSet U)] (encO res) k ∧
      k ≤ c * (Fintype.card V ^ 7 +
        Fintype.card V ^ (paperK + 2) * (Fintype.card V + 1) ^ (2 * paperK) + 1) ∧
      (∀ ord, res = some ord → ProcedureOrder G U ord) ∧
      (res = none → ∃ pre s, OrderFails G U (queueWith (scanPieces G U) ∅) pre s ∧ s ≤ U.card)

/-- The run of the main loop of the program from the vertex set `S` (paper.tex 1931):
`LoopTrace G S I k T` says that function 310 is called `k` times with a deletion, on the
successive vertex sets, and then exactly once more, on `I`, where it finds no edge; `T` is the
total number of steps of these `k + 1` calls. -/
inductive LoopTrace {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V → Finset V → ℕ → ℕ → Prop
  | final {S : Finset V} {t : ℕ} (h : Run G iterBody [encL (sortSet S)] Val.nil t) :
      LoopTrace G S S 0 t
  | step {S S' I : Finset V} {k t t' : ℕ}
      (h : Run G iterBody [encL (sortSet S)] (Val.cons (encL (sortSet S')) Val.nil) t)
      (rest : LoopTrace G S' I k t') : LoopTrace G S I (k + 1) (t + t')

/-- paper.tex 1931: on an even-hole-free graph with `n ≥ 1` vertices, the execution of the
algorithm (function 61) consists of `k` calls of the iteration that delete a vertex and
exactly one final call that finds no edge; apart from these calls it takes `6 (k + 1) + 2`
steps. The same `k` and `I` satisfy `AlgorithmReturns G k I`. -/
def loopDecomposition : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → 1 ≤ Fintype.card V → ∃ (I : Finset V) (k T steps : ℕ),
      LoopTrace G Finset.univ I k T ∧ AlgorithmReturns G k I ∧
      Run G algBody [encL (sortSet (Finset.univ : Finset V))]
        (Val.cons (encL (sortSet I)) Val.nil) steps ∧
      steps = T + 6 * (k + 1) + 2

/-- The body of the main loop (function 60), paper.tex 835-847 and 1931-1941: on an even-hole-free
graph with `n ≥ 1` vertices, started with a clock of at least `|S|` links and `sortSet S`, it
returns the one-member list `[sortSet I]` of a set `I` with `MainLoop G k S I`, in at most
`|clock| (c n^2 (n+1)^(2L) + 6) + 4` steps. -/
def mainLoopBody : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    EvenHoleFree G → 1 ≤ Fintype.card V → ∀ (clock : List V) (S : Finset V),
      S.card ≤ clock.length → ∃ (I : Finset V) (k steps : ℕ),
        Run G mainBody [encL clock, encL (sortSet S)] (Val.cons (encL (sortSet I)) Val.nil) steps ∧
        MainLoop G k S I ∧
        steps ≤ clock.length *
          (c * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ (2 * paperL) + 6) + 4

/-- The entries of the program are the bodies that the statements name: `prog f` is the named
body for every entry listed below (functions 61, 60, 310, 307, 35, 19, 18, 10, 6, 203, 204,
290, 291, 15, 31, 30, 26, 21, 23); the other function numbers used in this file are fixed by
the definition of `prog` (`CostProg`). -/
def entryBodies : Prop :=
  prog 61 = algBody ∧ prog 60 = mainBody ∧ prog 310 = iterBody ∧ prog 307 = procBody ∧
  prog 35 = sepSearchBody ∧ prog 19 = famBody ∧ prog 18 = poolStepBody ∧ prog 10 = pickBody ∧
  prog 6 = unionBody ∧ prog 203 = forestBody ∧ prog 204 = rootsBody ∧ prog 290 = tablesBody ∧
  prog 291 = lookBody ∧ prog 15 = eqListBody ∧ prog 31 = lexLtBody ∧ prog 30 = unionOfBody ∧
  prog 26 = keepNotBody ∧ prog 21 = compsBody ∧ prog 23 = hasIndepBody

/-- Further counting claims of `PaperStatements` used by sec:time: processing the `i`th vertex adds
at most `i` sets, hence at most `n` (1781), each `P` gives at most two sets `P_u(E)` (1872), `K ≥ 1` (1937), and
the subtrees of the children partition `D_v - v` (1905). -/
def countingClaimsMore : Prop :=
  Statement.poolStep ∧ Statement.twoChoices ∧ Statement.kPositive ∧ Statement.childrenPartition

/-! ## The test of a candidate and the number of searches (paper.tex 1766, 1797-1811) -/

/-- A bound for the number of partial choices that the search for an independent set of `q`
vertices among `p` candidates visits: each candidate is taken or skipped, and the search stops
when `q` vertices are chosen or no candidate is left. -/
def selNodes : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | q + 1, p + 1 => 1 + selNodes q p + selNodes (q + 1) p

/-- paper.tex 1811, the bound per test: there is a constant `c`, depending on `K` only, such
that (1) the per-vertex check (function 22), which tests one vertex against at most `K + 1`
chosen vertices, takes at most `c` steps, so that a completed test of a `(K+1)`-subset,
which consists of `K + 1` such checks along its choice, takes at most `(K + 1) c`; and (2) the
whole search (function 23) takes at most `c · selNodes (K+1) |xs|` steps in total, where
`selNodes` bounds the size of the full, unpruned tree of partial choices (not the number of
choices that the run actually visits). All graphs. -/
def subsetStep : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (a : V) (ch : List V), ch.length ≤ paperK + 1 → ∃ k,
      Run G antiBody [Val.vtx a, encL ch] (Val.bool (decide (∀ b ∈ ch, ¬ G.Adj a b))) k ∧
      k ≤ c) ∧
    (∀ xs : List V, ∃ (b : Bool) (k : ℕ),
      Run G hasIndepBody [encU (List.replicate (paperK + 1) ()), encL xs, encL []] (Val.bool b) k ∧
      k ≤ c * selNodes (paperK + 1) xs.length)

/-- paper.tex 1803-1811, the test of one candidate as the program executes it (function 28):
for a union `Z`, the vertex set of `J - Z`, its components, and inside each component the
search for an independent set of `K + 1` vertices of `B`. It answers whether every component
`R` of `J - Z` has `α(B ∩ R) ≤ K` (Eq. (3)) and takes at most `c (n^2 + n^(K+1))` steps.
The paper records the component of each vertex and examines the `(K+1)`-subsets of `B \ Z`;
the program instead runs the search of function 23 on `B ∩ R` for each component `R` in turn
and stops at the first component for which this search succeeds. The answer is the same. This bound applies
to all graphs with `n ≥ 1`. -/
def candidateTest : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J B Z : Finset V), 1 ≤ Fintype.card V → ∃ (b : Bool) (k : ℕ),
      Run G passesBody [encL (sortSet J), encL (sortSet B), encL (sortSet Z),
        encU (List.replicate (paperK + 1) ())] (Val.bool b) k ∧
      (b = true ↔ ∀ R : Finset V, Piece G (J \ Z) R → alpha G (B ∩ R) ≤ paperK) ∧
      k ≤ c * (Fintype.card V ^ 2 + Fintype.card V ^ (paperK + 1))

/-- paper.tex 1797, aggregate form: the result of the search (function 35, as the function
`sepL`) is the fold of the candidate step over the list `selsL` of complete choices of
`min(K, |C(J)|)` members of the family, and this list has as many entries as there are such
subfamilies. The per-call content of the actual run (one call of function 34 per choice, in
enumeration order) is `candidateMinimumInvariant` (`CostCountB`). -/
def candidateEvaluations : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V),
    (selsL (minU (List.replicate paperK ()) (famL (oracleOf G) (sortSet J)))
      (famL (oracleOf G) (sortSet J)) []).length =
      ((cliqueFamily G J).powersetCard (min paperK (cliqueFamily G J).card)).card ∧
    ∀ Bl : List V, sepL (oracleOf G) (sortSet J) Bl =
      (selsL (minU (List.replicate paperK ()) (famL (oracleOf G) (sortSet J)))
        (famL (oracleOf G) (sortSet J)) []).foldl
        (fun b s => evQ (oracleOf G) (sortSet J) Bl (List.replicate (paperK + 1) ()) s b) none

/-- paper.tex 1766: a successful run of the ordering procedure on `H = G[U]` makes at most
`|U|` searches (a failing run: `ordering`). All graphs. -/
def orderingSearches : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (s : ℕ),
    OrderRunSearches G U (queueWith (scanPieces G U) ∅) ord s → s ≤ U.card

/-! ## The degree as a function of the bounds (paper.tex 3644) -/

/-- eq:constants (paper.tex 939-942) with the numbers 23, 29, 2 as parameters:
`K = a (c(b) + c(c'))`, where `a` is the number of centres of lem:centres and `b`, `c'` are the
bounds of lem:localhit. -/
def boundK (a b c : ℕ) : ℕ := a * (cFun b + cFun c)

/-- The degree `2L + 3` of the running-time bound with `L = 3K + 1` and `K = boundK a b c`. -/
def degreeOf (a b c : ℕ) : ℕ := 2 * (3 * boundK a b c + 1) + 3

/-- paper.tex 3639-3644: the degree of the bound `n^3 (n+1)^(2L)` is `2L + 3` for every `L`;
with `L = 3K + 1` and `K = a (c(b) + c(c'))` it is 60449 at `(a, b, c') = (23, 29, 2)`; and it
decreases strictly when `L` decreases, when `a` decreases (for `b + c' ≥ 1`), and when `b` or
`c'` decreases (for `a ≥ 1`): every improvement of the bounds of lem:centres, lem:localhit or
of `L` lowers the degree. This is the arithmetic content of paper.tex 3644. -/
def degreeInBounds : Prop :=
  boundK 23 29 2 = paperK ∧ degreeOf 23 29 2 = 60449 ∧
  (∀ L : ℕ, ((Polynomial.X : Polynomial ℕ) ^ 3 * (Polynomial.X + 1) ^ (2 * L)).natDegree =
    2 * L + 3) ∧
  (∀ L L' : ℕ, L < L' → 2 * L + 3 < 2 * L' + 3) ∧
  (∀ a a' b c : ℕ, a < a' → 1 ≤ b + c → degreeOf a b c < degreeOf a' b c) ∧
  (∀ a b b' c : ℕ, 1 ≤ a → b < b' → degreeOf a b c < degreeOf a b' c) ∧
  (∀ a b c c' : ℕ, 1 ≤ a → c < c' → degreeOf a b c < degreeOf a b c')

/-! ## Counts of events in the runs (paper.tex 1725, 1749-1751, 1797, 1819-1820)

The statements below count events of the actual execution, with the evaluation `EvalT` of
`CostTrace`: `Ev.call g f` is a call of function `f` in the body of function `g`, `Ev.adj g`
an adjacency test in the body of function `g`, and `cnt e tr` the number of occurrences of
the event `e` in the event list `tr` of a run. -/

/-- `RunT G f args v k tr`: the run of function `f` of the program on the arguments `args`,
with the oracle of `G`, returns `v` in `k` steps with the list of events `tr`. -/
abbrev RunT {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ) (args : List (Val V (Fintype.card V))) (v : Val V (Fintype.card V)) (k : ℕ)
    (tr : List Ev) : Prop :=
  EvalT (Fintype.card V) (oracleOf G) prog f (argsEnv args) (prog f) v k tr

/-- The event list of a run is well defined: the runs with events are the runs of `Run`; value,
number of steps and event list of a run are unique; and a run has at most as many events as
steps. All graphs, all functions and arguments. -/
def eventCounts : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ) (args : List (Val V (Fintype.card V))) (v : Val V (Fintype.card V)) (k : ℕ),
    (Run G (prog f) args v k ↔ ∃ tr, RunT G f args v k tr) ∧
    ∀ (tr tr' : List Ev) (v' : Val V (Fintype.card V)) (k' : ℕ),
      RunT G f args v k tr → RunT G f args v' k' tr' →
        v = v' ∧ k = k' ∧ tr = tr' ∧ tr.length ≤ k

/-- paper.tex 1749-1751, aggregate form, the adjacency tests of the graph search: every run of
function 2 (scan of a list for the neighbors of one vertex) on a list `xs` makes exactly `|xs|`
adjacency tests; in every run of the search (function 3), the number of calls of function 2 is
at most the length of its clock, and the adjacency tests of function 2 number at most that
number of calls times the length of the list `un` of the vertices not reached at the start; in
every run of the computation of `U(x, r)` (function 6) on a set `S`, function 3 calls function 2
at most `|S| ≤ n` times and the adjacency tests of function 2 number at most
`(number of these calls + 1) * |S|`. The per-scan content (each scan on a different vertex of
`U(x, r)`, over a sublist of the list of `S`) is `searchVertexScans` (`CostCountB`). All
graphs. -/
def searchAdjacency : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (xs : List V) (u : V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
      RunT G 2 [encL xs, Val.vtx u] v k tr → cnt (Ev.adj 2) tr = xs.length) ∧
    (∀ (clock fr un re : List V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
      RunT G 3 [encL clock, encL fr, encL un, encL re] v k tr →
        cnt (Ev.call 3 2) tr ≤ clock.length ∧
        cnt (Ev.adj 2) tr ≤ cnt (Ev.call 3 2) tr * un.length) ∧
    (∀ (S : Finset V) (x r : V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
      RunT G 6 [encL (sortSet S), Val.vtx x, Val.vtx r] v k tr →
        cnt (Ev.call 3 2) tr ≤ S.card ∧
        cnt (Ev.adj 2) tr ≤ (cnt (Ev.call 3 2) tr + 1) * S.card ∧
        S.card ≤ Fintype.card V)

/-- paper.tex 1797, aggregate form: in every run of the search for a balanced separator
(function 35), the number of calls of the candidate function 34 by the enumeration (function
33) equals the number of subfamilies of `min(K, |C(J)|)` members of `C(J)`, which is at most
`(n+1)^(2K)`. That these calls are one per choice, in enumeration order, is
`candidateMinimumInvariant` (`CostCountB`). All graphs, all `J` and all lists `Bl`. -/
def candidateCalls : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (Bl : List V) (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
    RunT G 35 [encL (sortSet J), encL Bl] v k tr →
      cnt (Ev.call 33 34) tr =
        ((cliqueFamily G J).powersetCard (min paperK (cliqueFamily G J).card)).card ∧
      cnt (Ev.call 33 34) tr ≤ (Fintype.card V + 1) ^ (2 * paperK)

/-- paper.tex 1819-1820, aggregate form: for every complete choice `s`, its union passes the
test of Eq. (3) exactly when it is a balanced separator in the sense of `IsBalancedSeparator`;
and in every run of the search for a balanced separator (function 35), the number of calls of
the lexicographic comparison (function 31) by the candidate function 34 is at most the number
of passing complete choices. (The recursive calls of function 31, the events
`Ev.call 31 31`, are not counted.) The per-event content (which candidate each comparison
follows, the least union so far, exactly `p - 1` comparisons for `p ≥ 1` passing choices) is
`candidateMinimumInvariant` (`CostCountB`). All graphs, all `J` and all lists `Bl`. -/
def minimumComparisons : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (Bl : List V),
    (∀ s : List (List V),
      s ∈ selsL (minU (List.replicate paperK ()) (famL (oracleOf G) (sortSet J)))
        (famL (oracleOf G) (sortSet J)) [] →
      (passQ (oracleOf G) (sortSet J) Bl ((sortSet J).filter (unionQ (oracleOf G) s))
          (List.replicate (paperK + 1) ()) = true ↔
        IsBalancedSeparator G J Bl.toFinset
          ((sortSet J).filter (unionQ (oracleOf G) s)).toFinset)) ∧
    ∀ (v : Val V (Fintype.card V)) (k : ℕ) (tr : List Ev),
      RunT G 35 [encL (sortSet J), encL Bl] v k tr →
        cnt (Ev.call 34 31) tr ≤
          ((selsL (minU (List.replicate paperK ()) (famL (oracleOf G) (sortSet J)))
            (famL (oracleOf G) (sortSet J)) []).filter
            (fun s => passQ (oracleOf G) (sortSet J) Bl
              ((sortSet J).filter (unionQ (oracleOf G) s))
              (List.replicate (paperK + 1) ()))).length

/-- paper.tex 1725: the lists of the program. `sortSet S` lists the set `S` in the fixed order,
without repetition. The sets passed between the procedures are such lists: every run of the
union computation (function 6), of the construction of `C(J)` (function 19) and of the search
for a balanced separator (function 35) on such lists returns such lists (the union; every member
of the family; the separator), and the main loop passes the remaining vertex set as such a list
(`LoopTrace`, `loopDecomposition`, `iteration`). Internal lists in another order: function 21
returns each component as a list without repetition in the reverse of the order in which its
search scans the vertices (its start vertex last; for a single edge on the input list `[u, w]`
the component list is `[w, u]`), and the forest lists the children of a vertex and the roots in
the order in which these searches find them. The lists of function 21 are used by the test of
Eq. (3) (function 28), which is correct and has its bound for lists `Jl`, `Bl`, `Zl` in any
order, `Jl` without repetition (last part below); by the ordering procedure (functions 305 and
307), which puts each list in the fixed order with function 303 before passing it on
(`EHFPaper.Lang.roundRecompute`); and by the forest construction (functions 202 and 204), which
uses only the last member of each list, the first vertex of its component in the ordering.
`componentListsUse` (`CostCountB`) states the last two uses for every run; the table passes need
only the members of the lists of children (`ForestOf`). All graphs. -/
def fixedOrder : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ S : Finset V, (sortSet S).Pairwise (· ≤ ·) ∧ (sortSet S).Nodup ∧
      (sortSet S).toFinset = S) ∧
    (∀ (S : Finset V) (x r : V) (v : Val V (Fintype.card V)) (k : ℕ),
      Run G unionBody [encL (sortSet S), Val.vtx x, Val.vtx r] v k →
        v = encL (sortSet (unionIn G S x r))) ∧
    (∀ (J : Finset V) (v : Val V (Fintype.card V)) (k : ℕ),
      Run G famBody [encL (sortSet J)] v k →
        ∃ F : List (List V), v = encLL F ∧ (∀ l, l ∈ F → l = sortSet l.toFinset) ∧
          ∀ X : Finset V, X ∈ cliqueFamily G J ↔ ∃ l, l ∈ F ∧ l.toFinset = X) ∧
    (∀ (J : Finset V) (Bl : List V) (v : Val V (Fintype.card V)) (k : ℕ),
      Run G sepSearchBody [encL (sortSet J), encL Bl] v k →
        v = encO ((search G J Bl.toFinset).map sortSet)) ∧
    (∀ (R : Finset V) (v : Val V (Fintype.card V)) (k : ℕ),
      Run G compsBody [encL (sortSet R), encL (sortSet R)] v k →
        ∃ comps : List (List V), v = encLL comps ∧ (∀ C, C ∈ comps → C.Nodup) ∧
          ∀ Q : Finset V, Piece G R Q ↔ ∃ C, C ∈ comps ∧ C.toFinset = Q) ∧
    (∀ (q : ℕ) (Jl Bl Zl : List V), Jl.Nodup → ∃ (b : Bool) (k : ℕ),
      Run G passesBody [encL Jl, encL Bl, encL Zl, encU (List.replicate (q + 1) ())]
        (Val.bool b) k ∧
      (b = true ↔ ∀ R : Finset V, Piece G (Jl.toFinset \ Zl.toFinset) R →
        alpha G (Bl.toFinset ∩ R) ≤ q) ∧
      k ≤ Jl.length * (5 * Zl.length + 9) + Jl.length * (13 * Jl.length + 29) +
        2 * Jl.length * (5 * Bl.length + 19) +
        (5 * (q + 1) + 16) * (2 * Jl.length) ^ (q + 1) + 12)

end EHFPaper.CostStatement
