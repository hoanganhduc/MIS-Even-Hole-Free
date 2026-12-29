import Statements.CostTabA
import Statements.CostTrace

/-!
# Operation count of sec:time: statements on the tables (paper.tex 1865-1910)

The values that the dynamic program computes on a graph (`tF`, `tRs`, `tT`, `tVT`), and one
`Prop` for each claim of the text about the tables that is not in `CostStatements`: forming a
set `P_u(E)` (1877), the invariant of the tables (1883-1886), one search (1883-1884), the
searches and the work along one edge of the forest (1899), the initialization and the
comparison of the choices (1908), the values of the forest functions (1836), and the split of
the total of function 290. No statement is proved in this file; the proofs are in `CostTabD`.

All statements concern the one program `prog` with the oracle of `G` and integers between 0
and `n = |V(G)|`. Running-time bounds count evaluation steps (`Eval`), and `CostOps` turns steps
into the paper's operations; counts of calls use the evaluation with events (`EvalT`, `cnt`);
the other bounds concern the sizes of families and lists and the number of choices.
"The table hypothesis" below means: `ord` lists the vertices of `U` without repetition and
`α(B_v) ≤ L` for every `v ∈ U`. It is the part of the hypotheses of
`CostStatement.tablePasses` that these statements need (they do not assume `A ⊆ U` or
`n ≥ 1` unless they say so).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang

section Values

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The forest computed by function 203. -/
def tF (U : Finset V) (ord : List V) : List (V × List V × List V) :=
  forestL (oracleOf G) (sortSet U) ord

/-- The roots computed by function 204. -/
def tRs (ord : List V) : List V := lastsL (compsL (oracleOf G) ord ord)

/-- The families computed by the first pass. -/
def tT (U : Finset V) (ord : List V) : List (V × List (List V)) :=
  forwardL (oracleOf G) (tF G U ord) (tF G U ord) (initL (tRs G ord))

/-- The tables computed by the second pass. -/
def tVT (U A : Finset V) (ord : List V) : List (V × List (Row V)) :=
  backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) (tF G U ord)

end Values

end EHFPaper.Lang

namespace EHFPaper.CostStatementB

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang

/-- paper.tex 1877 with Eq. (5) (1063-1066): for a child `u` of `v`, function 211 forms the set
`P_u(E)` from the increasing lists of `D_u` and `P` in at most `c (n+1)` steps; `E = {v}` when
the flag is set and `E = ∅` otherwise. All graphs, every list `ord` of the vertices of `U`
without repetition. -/
def projectionStep : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (v u : V) (P : Finset V) (e : Bool),
    ord.Nodup → ord.toFinset = U → u ∈ children G ord v → ∃ k,
      Eval (Fintype.card V) (oracleOf G) prog
        (argsEnv [encL (sortSet (subtreeSet G ord u)), encL (sortSet P), Val.vtx v, Val.bool e])
        projBody (encL (sortSet (projection G U ord u P (bif e then {v} else ∅)))) k ∧
      k ≤ c * (Fintype.card V + 1)

/-- paper.tex 1883-1886 (and 1068-1080): under the table hypothesis, the first pass (function
215) evaluates to the families `tT` and the second pass (function 220) to the tables `tVT`;
for every vertex `v` of `U`, the key lists of the rows of the table at `v` are pairwise
different, a list is a key exactly when it is `sortSet P` (the increasing list) of a set `P`
obtained at `v` by the generation procedure, the entry of the row with key `sortSet P` is
`storedEntry G U ord A v P`, and there are at most `(n+1)^L` rows. Since the keys are
increasing lists, list equality of keys is set equality. -/
def tableInvariant : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
      (∃ k, Eval (Fintype.card V) (oracleOf G) prog
        (argsEnv [encF (tF G U ord), encF (tF G U ord), encKT (initL (tRs G ord))])
        forwardBody (encKT (tT G U ord)) k) ∧
      (∃ k, Eval (Fintype.card V) (oracleOf G) prog
        (argsEnv [encF (tF G U ord), encKT (tT G U ord), encL (sortSet A), encF (tF G U ord)])
        backwardBody (encVT (tVT G U A ord)) k) ∧
      ∀ v, v ∈ U →
        ((assocL (oracleOf G) v [] (tVT G U A ord)).map (fun row => row.1)).Nodup ∧
        (∀ K, K ∈ (assocL (oracleOf G) v [] (tVT G U A ord)).map (fun row => row.1) ↔
          ∃ P, Obtained G U ord v P ∧ K = sortSet P) ∧
        (∀ row, row ∈ assocL (oracleOf G) v [] (tVT G U A ord) →
          ∃ P, row.1 = sortSet P ∧ storedEntry G U ord A v P = some row.2) ∧
        (assocL (oracleOf G) v [] (tVT G U A ord)).length ≤ (Fintype.card V + 1) ^ paperL

/-- paper.tex 1883-1884: one search of the generation procedure (function 212): a list `cand`
of at most `n` vertices is compared with the lists in the accumulator `acc` and put in front of
`acc` when it is not a member (list membership), in at most `c (n+1) (|acc|+1)` steps. List
membership is set membership when all lists are increasing lists of sets (`sortSet`), as in
the runs of the program (`tableInvariant`, `accumulatorBound`). All graphs. -/
def generationSearch : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cand : List V) (acc : List (List V)), cand.length ≤ Fintype.card V → ∃ k,
      Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL cand, encLL acc]) insBody
        (encLL (if cand ∈ acc then acc else cand :: acc)) k ∧
      k ≤ c * (Fintype.card V + 1) * (acc.length + 1)

/-- paper.tex 1872 and 1899, the arithmetic count: if `α(B_v) ≤ L`, the number of pairs `(P, E)`
with `P ∈ P_v` and `E ⊆ {v} \ P` is at most `2 (n+1)^L` (each `P` gives at most two sets
`P_u(E)`). The searches of the runs along one edge are counted in `firstPassSearches` (first
pass) and `secondPassSearchesPerChild` (`CostTabPropsB`, second pass). -/
def searchesPerEdge : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V) (v : V), alpha G (boundarySet G U ord v) ≤ paperL →
      (∑ P ∈ forbiddenFamily G U ord v, (({v} \ P).powerset).card) ≤
        2 * (Fintype.card V + 1) ^ paperL

/-- paper.tex 1867-1899, first pass along one edge `v u` of the forest (function 213), aggregate
form, under the table hypothesis: from the family stored at `v` it produces the family of `u`,
the increasing list of every set obtained at `u` once, in at most
`c (n+1)^L ((n+1) ((n+1)^L + 1))` steps in total. The number of searches
is `firstPassSearches`; the comparisons of each search, `generationComparisons`
(`CostTabPropsB`). -/
def edgeGeneration : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ v, v ∈ U → ∀ u, u ∈ children G ord v → ∃ (Ks : List (List V)) (k : ℕ),
      Eval (Fintype.card V) (oracleOf G) prog
        (argsEnv [encL (sortSet (subtreeSet G ord u)), Val.vtx v,
          encLL (assocL (oracleOf G) v [] (tT G U ord)), encLL []])
        genKidBody (encLL Ks) k ∧
      Ks.Nodup ∧ (∀ K, K ∈ Ks ↔ ∃ P, Obtained G U ord u P ∧ K = sortSet P) ∧
      k ≤ c * ((Fintype.card V + 1) ^ paperL *
        ((Fintype.card V + 1) * ((Fintype.card V + 1) ^ paperL + 1)))

/-- paper.tex 1908: three bounds behind the paper's `O(n^2 (n+1)^L)` total for initializing the
entries and comparing the available choices: for the roots, for one entry, and for the number of
entries times the cost of one entry. The subtotal of one run of the table program is not stated
separately; `CostStatement.tablePasses` bounds the whole run, this work included. (a) The
families of the roots are set up in at most `c (n+1)`
steps (function 216). (b) At one entry with `|A| ≤ n` and `|K| ≤ n`, if the exclusion sum `r0`
over the children (function 217) has score at most `n` and, when `v ∉ K`, the inclusion sum `r1`
has `1 + r1.1 ≤ n`, then function 218 takes, beyond these sums (counted with the searches), at
most `c (n+1)` steps. It returns `r0` if `v ∈ K`; otherwise it compares `r0.1` with `1 + r1.1`
and returns the larger score with the flag of the choice attaining it, where the inclusion flag
is `false` if `v ∈ A` and the two flags are combined by disjunction on a tie. (c) If `α(B_v) ≤ L` for
every `v ∈ U` and `n ≥ 1`, then `c (n+1)` times the number of entries `Σ_v |P_v|` is at most
`2 c n^2 (n+1)^L`. -/
def initAndChoices : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ rs : List V, rs.length ≤ Fintype.card V → ∃ k,
      Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL rs]) initBody
        (encKT (initL rs)) k ∧ k ≤ c * (Fintype.card V + 1)) ∧
    (∀ (F : List (V × List V × List V)) (VT : List (V × List (Row V))) (A K kids : List V)
      (v : V) (r0 r1 : ℕ × Bool) (k0 k1 : ℕ),
      A.length ≤ Fintype.card V → K.length ≤ Fintype.card V →
      Eval (Fintype.card V) (oracleOf G) prog
        (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
        sumKidsBody (encEnt r0) k0 →
      r0.1 ≤ Fintype.card V →
      (v ∉ K → Eval (Fintype.card V) (oracleOf G) prog
        (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool true, encL kids])
        sumKidsBody (encEnt r1) k1 ∧ 1 + r1.1 ≤ Fintype.card V) →
      ∃ k, Eval (Fintype.card V) (oracleOf G) prog
          (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL K, encL kids]) entryBody
          (encEnt (if v ∈ K then r0
            else contL r0.1 r0.2 (1 + r1.1) (if v ∈ A then false else r1.2))) k ∧
        k ≤ k0 + k1 + c * (Fintype.card V + 1)) ∧
    (∀ (U : Finset V) (ord : List V),
      (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) → 1 ≤ Fintype.card V →
      (∑ v ∈ U, (forbiddenFamily G U ord v).card) * (c * (Fintype.card V + 1)) ≤
        2 * c * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ paperL)

/-- paper.tex 1836 and 1069 (the values used in `tableInvariant`): functions 203 and 204 return
the forest `tF` and the roots `tRs`, and function 216 the families of the roots, from which the
first pass starts; `tF` describes the forest of `H = G[U]` (`ForestOf`). All graphs, every
list `ord` of the vertices of `U` without repetition. -/
def forestValues : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
      (∃ k, Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL (sortSet U), encL ord])
        forestBody (encF (tF G U ord)) k) ∧
      (∃ k, Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL ord]) rootsBody
        (encL (tRs G ord)) k) ∧
      (∃ k, Eval (Fintype.card V) (oracleOf G) prog (argsEnv [encL (tRs G ord)]) initBody
        (encKT (initL (tRs G ord))) k) ∧
      ForestOf G U ord (tF G U ord)

/-- paper.tex 1872-1884 and 1899, first pass, one edge `v u` of the forest (function 213), under
the table hypothesis: the steps are at most `2 (n+1)^L` times the bound
`c (n+1) ((n+1)^L + 1)` of one search (`generationSearch`),
plus `c (n+1)` for each of the at most `(n+1)^L` sets stored at `v` (testing whether `v` is in
the set and forming the one or two sets `P_u(E)` it allows: only `E = ∅` when `v` is in the
set), plus `c`. The result is the family of `u`. -/
def edgeFirstPass : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ v, v ∈ U → ∀ u, u ∈ children G ord v → ∃ (Ks : List (List V)) (k : ℕ),
      Eval (Fintype.card V) (oracleOf G) prog
        (argsEnv [encL (sortSet (subtreeSet G ord u)), Val.vtx v,
          encLL (assocL (oracleOf G) v [] (tT G U ord)), encLL []])
        genKidBody (encLL Ks) k ∧
      Ks.Nodup ∧ (∀ K, K ∈ Ks ↔ ∃ P, Obtained G U ord u P ∧ K = sortSet P) ∧
      k ≤ 2 * (Fintype.card V + 1) ^ paperL *
            (c * (Fintype.card V + 1) * ((Fintype.card V + 1) ^ paperL + 1)) +
          (Fintype.card V + 1) ^ paperL * (c * (Fintype.card V + 1)) + c

/-- paper.tex 1872-1886, 1899 and 1908, second pass at one vertex `v` (function 219 with the table of
the later vertices that function 220 passes to it), under the table hypothesis: the steps are at
most, for each child of `v` (each edge of the forest at `v`), `2 (n+1)^L` times the sum of the
bound `c (n+1) ((n+1)^L + 1)` of one search (`CostStatement.lookup`) and `c (n+1)` (forming the
set and locating the table of the child); plus `c (n+1)` for each of the at most `(n+1)^L`
entries (comparison of the choices); plus `c`. The result is the list of rows of the table at
`v`. -/
def edgeSecondPass : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ (npre t : List (V × List V × List V)) (nd : V × List V × List V),
      tF G U ord = npre ++ nd :: t → ∃ k,
        Eval (Fintype.card V) (oracleOf G) prog
          (argsEnv [encF (tF G U ord),
            encVT (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t),
            encL (sortSet A), Val.vtx nd.1, encL nd.2.2,
            encLL (assocL (oracleOf G) nd.1 [] (tT G U ord))])
          rowsForBody (encRowsN (assocL (oracleOf G) nd.1 [] (tVT G U A ord))) k ∧
        k ≤ nd.2.2.length * (2 * (Fintype.card V + 1) ^ paperL *
              (c * (Fintype.card V + 1) * ((Fintype.card V + 1) ^ paperL + 1) +
                c * (Fintype.card V + 1))) +
            (Fintype.card V + 1) ^ paperL * (c * (Fintype.card V + 1)) + c

/-- paper.tex 1836 and 1899-1910, the total of function 290 split as in the text: under the
table hypothesis and `n ≥ 1`, function 290 returns a flag that is `true` exactly when
`tableAnswer G U ord A` holds, and its steps are at most `n = |V|` (an upper bound on the number
of forest edges) times the per-edge terms of `edgeFirstPass`, plus `n` times the per-child term
of `edgeSecondPass`, plus `c n^2 (n+1)^L` for everything else: the forest and the roots, the
initialization of the families, locating the families and tables of the vertices, the
comparison of the choices at all entries, and the test at the roots (paper.tex 1908). -/
def passesSplit : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) → 1 ≤ Fintype.card V →
      ∃ (b : Bool) (k : ℕ),
        Eval (Fintype.card V) (oracleOf G) prog
          (argsEnv [encL (sortSet U), encL (sortSet A), encL ord]) tablesBody (Val.bool b) k ∧
        (b = true ↔ tableAnswer G U ord A) ∧
        k ≤ Fintype.card V * (2 * (Fintype.card V + 1) ^ paperL *
              (c * (Fintype.card V + 1) * ((Fintype.card V + 1) ^ paperL + 1)) +
              (Fintype.card V + 1) ^ paperL * (c * (Fintype.card V + 1))) +
            Fintype.card V * (2 * (Fintype.card V + 1) ^ paperL *
              (c * (Fintype.card V + 1) * ((Fintype.card V + 1) ^ paperL + 1) +
                c * (Fintype.card V + 1))) +
            c * Fintype.card V ^ 2 * (Fintype.card V + 1) ^ paperL

/-- paper.tex 1883-1886, the accumulator during the generation of the family of a child `u` of
`v` (function 213): after any initial part `Ks1` of the family stored at `v` has been
processed, the accumulator `genKidL … Ks1 []` holds pairwise different sets obtained at `u`
and has at most `(n+1)^L` members; so has the accumulator between the two insertions for the
next set; and function 213, called on the remaining part with this accumulator, returns the
completed family of `u`. Under the table hypothesis. -/
def accumulatorBound : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ v, v ∈ U → ∀ u, u ∈ children G ord v → ∀ Ks1 Ks2 : List (List V),
      assocL (oracleOf G) v [] (tT G U ord) = Ks1 ++ Ks2 →
        (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 []).Nodup ∧
        (∀ K, K ∈ genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [] →
          ∃ P, Obtained G U ord u P ∧ K = sortSet P) ∧
        (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 []).length ≤
          (Fintype.card V + 1) ^ paperL ∧
        (∀ K rest, Ks2 = K :: rest →
          (insQ (oracleOf G) (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])
            (projL (oracleOf G) v false K (sortSet (subtreeSet G ord u)))).length ≤
              (Fintype.card V + 1) ^ paperL) ∧
        ∃ k, Eval (Fintype.card V) (oracleOf G) prog
          (argsEnv [encL (sortSet (subtreeSet G ord u)), Val.vtx v, encLL Ks2,
            encLL (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])])
          genKidBody
          (encLL (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v
            (assocL (oracleOf G) v [] (tT G U ord)) [])) k

/-- paper.tex 1899, first pass, as a count of calls (events of `CostTrace`): while function 213
processes one edge `v u` of the forest, function 212 calls the search function 16 at most
`2 (n+1)^L` times; the result is the family of `u`. Under the table hypothesis. -/
def firstPassSearches : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ v, v ∈ U → ∀ u, u ∈ children G ord v → ∃ (Ks : List (List V)) (k : ℕ) (tr : List Ev),
      EvalT (Fintype.card V) (oracleOf G) prog 213
        (argsEnv [encL (sortSet (subtreeSet G ord u)), Val.vtx v,
          encLL (assocL (oracleOf G) v [] (tT G U ord)), encLL []])
        genKidBody (encLL Ks) k tr ∧
      (∀ K, K ∈ Ks ↔ ∃ P, Obtained G U ord u P ∧ K = sortSet P) ∧
      cnt (Ev.call 212 16) tr ≤ 2 * (Fintype.card V + 1) ^ paperL

/-- paper.tex 1899, second pass, aggregate count of calls: while function 219 computes the rows
of the table at one vertex, with the table of the later vertices that function 220 passes to
it, function 217 calls the search function 291 at most `2 (n+1)^L` times the number of
children of the vertex, in total over all children. The count for each child (each edge of the
forest at this vertex) is `secondPassSearchesPerChild` (`CostTabPropsB`). Under the table
hypothesis. -/
def secondPassSearches : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ (npre t : List (V × List V × List V)) (nd : V × List V × List V),
      tF G U ord = npre ++ nd :: t → ∃ (k : ℕ) (tr : List Ev),
        EvalT (Fintype.card V) (oracleOf G) prog 219
          (argsEnv [encF (tF G U ord),
            encVT (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t),
            encL (sortSet A), Val.vtx nd.1, encL nd.2.2,
            encLL (assocL (oracleOf G) nd.1 [] (tT G U ord))])
          rowsForBody (encRowsN (assocL (oracleOf G) nd.1 [] (tVT G U A ord))) k tr ∧
        cnt (Ev.call 217 291) tr ≤ nd.2.2.length * (2 * (Fintype.card V + 1) ^ paperL)

/-- paper.tex 3642 (and 1883-1886): one search in the table at a vertex `v` (function 291)
compares the query with at most as many stored sets as the table has rows (calls of the
comparison function 15), and the table has at most `(n+1)^L` rows. Under the table
hypothesis; `K` is any query list. -/
def searchComparisons : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ v, v ∈ U → ∀ K : List V, ∃ (k : ℕ) (tr : List Ev),
      EvalT (Fintype.card V) (oracleOf G) prog 291
        (argsEnv [encL K, encRowsN (assocL (oracleOf G) v [] (tVT G U A ord))]) lookBody
        (encOpt (lookL (oracleOf G) K (assocL (oracleOf G) v [] (tVT G U A ord)))) k tr ∧
      cnt (Ev.call 291 15) tr ≤ (assocL (oracleOf G) v [] (tVT G U A ord)).length ∧
      (assocL (oracleOf G) v [] (tVT G U A ord)).length ≤ (Fintype.card V + 1) ^ paperL

end EHFPaper.CostStatementB
