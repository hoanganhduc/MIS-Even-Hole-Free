import Statements.CostTabProps

/-!
# Operation count of sec:time: each search of the first pass, each child in the second pass

Two relations on top of the evaluation with events `EvalT` of `CostTrace`, used to state counts
of single searches and of single children (paper.tex 1883-1899, 3642):

* `SubRun`: a call made during an evaluation, at any depth, together with the run of the called
  function (its value, number of steps and events) and its position: the events of the
  evaluation before the event of the call;
* `EvalA`: `EvalT` in which every event also records the argument values of the invocation that
  makes it, and for a call the argument values passed; forgetting them gives the events of
  `EvalT` (`CostTabE`).

The statements are about the runs that `CostStatementB.firstPassSearches` and
`CostStatementB.secondPassSearches` count; the proofs are in `CostTabE`.
-/

set_option linter.unusedVariables false

namespace EHFPaper.Lang

/-- A call at any depth of an evaluation: `SubRun n o P c f vs w k tr g ρ e pre` says that while
the expression `e` of the body of function `g` is evaluated in `ρ`, function `c` calls function
`f` on the argument values `vs`, this run of `f` returns `w` in `k` steps with the events `tr`,
and `pre` is the list of the events of the evaluation of `e` before the event of this call. The
rules follow those of `EvalT`: `here` is a call made by `e` itself, `inCall` a call inside the
run of a function that `e` calls, the other rules follow the evaluation of `e`. -/
inductive SubRun {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) (c f : ℕ) (vs : List (Val ι n))
    (w : Val ι n) (k : ℕ) (tr : List Ev) : ℕ → Env ι n → Expr → List Ev → Prop
  | here {g : ℕ} {ρ : Env ι n} {x f' : ℕ} {args : List ℕ} {body : Expr}
      (hg : g = c) (hf : f' = f) (hargs : args.map ρ = vs)
      (hrun : EvalT n o P f (argsEnv vs) (P f) w k tr) :
      SubRun n o P c f vs w k tr g ρ (.letC x f' args body) []
  | inCall {g : ℕ} {ρ : Env ι n} {x f' : ℕ} {args : List ℕ} {body : Expr}
      {vals : List (Val ι n)} {pre : List Ev} (hargs : args.map ρ = vals)
      (h : SubRun n o P c f vs w k tr f' (argsEnv vals) (P f') pre) :
      SubRun n o P c f vs w k tr g ρ (.letC x f' args body) (Ev.call g f' :: pre)
  | inBody {g : ℕ} {ρ : Env ι n} {x f' : ℕ} {args : List ℕ} {body : Expr}
      {vals : List (Val ι n)} {w' : Val ι n} {k' : ℕ} {tr' pre : List Ev}
      (hargs : args.map ρ = vals) (hc : EvalT n o P f' (argsEnv vals) (P f') w' k' tr')
      (h : SubRun n o P c f vs w k tr g (ρ.set x w') body pre) :
      SubRun n o P c f vs w k tr g ρ (.letC x f' args body) (Ev.call g f' :: (tr' ++ pre))
  | letA {g : ℕ} {ρ : Env ι n} {x : ℕ} {a : Atom} {body : Expr} {w' : Val ι n} {pre : List Ev}
      (ha : evalAtom o ρ a = some w') (h : SubRun n o P c f vs w k tr g (ρ.set x w') body pre) :
      SubRun n o P c f vs w k tr g ρ (.letA x a body) (atomEv g a ++ pre)
  | ifT {g : ℕ} {ρ : Env ι n} {x : ℕ} {t e : Expr} {pre : List Ev} (hx : ρ x = .bool true)
      (h : SubRun n o P c f vs w k tr g ρ t pre) :
      SubRun n o P c f vs w k tr g ρ (.ifE x t e) pre
  | ifF {g : ℕ} {ρ : Env ι n} {x : ℕ} {t e : Expr} {pre : List Ev} (hx : ρ x = .bool false)
      (h : SubRun n o P c f vs w k tr g ρ e pre) :
      SubRun n o P c f vs w k tr g ρ (.ifE x t e) pre
  | caseNil {g : ℕ} {ρ : Env ι n} {x hd tl : ℕ} {nilCase consCase : Expr} {pre : List Ev}
      (hx : ρ x = .nil) (h : SubRun n o P c f vs w k tr g ρ nilCase pre) :
      SubRun n o P c f vs w k tr g ρ (.caseL x nilCase hd tl consCase) pre
  | caseCons {g : ℕ} {ρ : Env ι n} {x hd tl : ℕ} {nilCase consCase : Expr} {a b : Val ι n}
      {pre : List Ev} (hx : ρ x = .cons a b)
      (h : SubRun n o P c f vs w k tr g ((ρ.set hd a).set tl b) consCase pre) :
      SubRun n o P c f vs w k tr g ρ (.caseL x nilCase hd tl consCase) pre

/-- An event of `EvalT` (`ev`) with the argument values of the invocation of the function that
makes it (`inv`) and, for a call, the argument values passed to the called function
(`callArgs`, empty for a primitive). -/
structure EvA (ι : Type) (n : ℕ) where
  ev : Ev
  inv : List (Val ι n)
  callArgs : List (Val ι n)

/-- The events of one primitive in the body of a function invoked on `cur`. -/
def atomEvA {ι : Type} {n : ℕ} (g : ℕ) (cur : List (Val ι n)) (a : Atom) : List (EvA ι n) :=
  (atomEv g a).map (fun e => EvA.mk e cur [])

/-- `EvalT` with the arguments of the invocations: `EvalA n o P g cur ρ e v c tr` says that the
expression `e` of the body of function `g`, invoked on the argument values `cur`, evaluates in
`ρ` to `v` in `c` steps with the events `tr`; every event records `cur`, and a called function
is invoked on the values of its arguments. -/
inductive EvalA {ι : Type} (n : ℕ) (o : Oracle ι) (P : Prog) :
    ℕ → List (Val ι n) → Env ι n → Expr → Val ι n → ℕ → List (EvA ι n) → Prop
  | ret {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {x : ℕ} {v : Val ι n} (h : ρ x = v) :
      EvalA n o P g cur ρ (.ret x) v 1 []
  | letA {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {x : ℕ} {a : Atom} {body : Expr}
      {w v : Val ι n} {c : ℕ} {tr : List (EvA ι n)}
      (ha : evalAtom o ρ a = some w) (hb : EvalA n o P g cur (ρ.set x w) body v c tr) :
      EvalA n o P g cur ρ (.letA x a body) v (c + 1) (atomEvA g cur a ++ tr)
  | letC {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {x f : ℕ} {args : List ℕ} {body : Expr}
      {vals : List (Val ι n)} {w v : Val ι n} {c1 c2 : ℕ} {tr1 tr2 : List (EvA ι n)}
      (hargs : args.map ρ = vals) (hc : EvalA n o P f vals (argsEnv vals) (P f) w c1 tr1)
      (hb : EvalA n o P g cur (ρ.set x w) body v c2 tr2) :
      EvalA n o P g cur ρ (.letC x f args body) v (c1 + c2 + 1)
        (EvA.mk (Ev.call g f) cur vals :: (tr1 ++ tr2))
  | ifT {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n}
      {c : ℕ} {tr : List (EvA ι n)} (hx : ρ x = .bool true) (ht : EvalA n o P g cur ρ t v c tr) :
      EvalA n o P g cur ρ (.ifE x t e) v (c + 1) tr
  | ifF {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {x : ℕ} {t e : Expr} {v : Val ι n}
      {c : ℕ} {tr : List (EvA ι n)} (hx : ρ x = .bool false) (he : EvalA n o P g cur ρ e v c tr) :
      EvalA n o P g cur ρ (.ifE x t e) v (c + 1) tr
  | caseNil {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {x hd tl : ℕ}
      {nilCase consCase : Expr} {v : Val ι n} {c : ℕ} {tr : List (EvA ι n)}
      (hx : ρ x = .nil) (hn : EvalA n o P g cur ρ nilCase v c tr) :
      EvalA n o P g cur ρ (.caseL x nilCase hd tl consCase) v (c + 1) tr
  | caseCons {g : ℕ} {cur : List (Val ι n)} {ρ : Env ι n} {x hd tl : ℕ}
      {nilCase consCase : Expr} {a b v : Val ι n} {c : ℕ} {tr : List (EvA ι n)}
      (hx : ρ x = .cons a b) (hk : EvalA n o P g cur ((ρ.set hd a).set tl b) consCase v c tr) :
      EvalA n o P g cur ρ (.caseL x nilCase hd tl consCase) v (c + 1) tr

/-- The child that an invocation of function 217 (arguments `F VT v K e kids`) processes: the
first member of `kids`, the list of the children not processed yet. -/
def firstKid {ι : Type} {n : ℕ} (inv : List (Val ι n)) : Option ι :=
  match inv.getD 5 .nil with
  | .cons (.vtx u) _ => some u
  | _ => none

/-- The number of searches in a table (calls of function 291 by function 217) in the events
`tr` that are made by an invocation of function 217 whose child (`firstKid`) satisfies `q`. -/
def lookupsWith {ι : Type} {n : ℕ} (q : Option ι → Bool) : List (EvA ι n) → ℕ
  | [] => 0
  | x :: l =>
    (bif decide (x.ev = Ev.call 217 291) && q (firstKid x.inv) then 1 else 0) + lookupsWith q l

/-- paper.tex 1899: the lookups for the child `u` in the events `tr`: the calls of function 291
made by the invocations of function 217 that process `u` (function 217 on the children
`u :: t` first lets function 217 on `t` do the rest, then looks up the set `P_u(E)` in the table
of `u`). -/
def childLookups {ι : Type} {n : ℕ} [DecidableEq ι] (u : ι) (tr : List (EvA ι n)) : ℕ :=
  lookupsWith (fun w => decide (w = some u)) tr

section ArgsB

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The arguments of function 213 for the edge `v u` of the forest, as in
`CostStatementB.firstPassSearches`: `D_u`, `v`, the family stored at `v`, the empty family. -/
noncomputable def genArgs (U : Finset V) (ord : List V) (v u : V) : List (Val V (Fintype.card V)) :=
  [encL (sortSet (subtreeSet G ord u)), Val.vtx v, encLL (assocL (oracleOf G) v [] (tT G U ord)),
    encLL []]

/-- The arguments of function 219 at the node `nd` of the forest whose later nodes are `t`, as
in `CostStatementB.secondPassSearches`: the forest, the tables of the later vertices, `A`, the
vertex, its children, the family stored at it. -/
def rowsArgs (U A : Finset V) (ord : List V) (t : List (V × List V × List V))
    (nd : V × List V × List V) : List (Val V (Fintype.card V)) :=
  [encF (tF G U ord), encVT (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t),
    encL (sortSet A), Val.vtx nd.1, encL nd.2.2, encLL (assocL (oracleOf G) nd.1 [] (tT G U ord))]

end ArgsB

end EHFPaper.Lang

namespace EHFPaper.CostStatementB

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance EHFPaper.Lang

/-- paper.tex 1883-1886 and 3642, each search of the generation procedure: for an ordering `ord` of
`U` without repetitions with `α(B_v) ≤ L` for every `v ∈ U`, for every edge `v u` of the forest, in the
run of function 213 of `firstPassSearches` with the events `tr` (it returns the family of `u` and
makes at most `2 (n+1)^L` searches): for every event "function 212 calls function 16" in `tr`, with
the events `pre` before it, `SubRun` finds at the position `pre` a membership search (a run of
function 16 called by function 212) whose events come right after that event; every search found by
`SubRun` at a position `pre` has its call event right after `pre` in `tr` and its events right after
that call event; it is a search for `P_u(∅)`, or for `P_u({v})` when `v ∉ P`, where `P` is obtained
at `v` and stored after `Ks1`, in the current accumulator `acc` (the family generated from `Ks1`,
plus `P_u(∅)` for `P_u({v})`), which holds pairwise different sets obtained at `u`; the search calls
the comparison function 15 at most `|acc|` times and `|acc| ≤ (n+1)^L`. Conversely each of these
searches takes place. -/
def generationComparisons : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ v, v ∈ U → ∀ u, u ∈ children G ord v → ∃ (Ks : List (List V)) (k : ℕ) (tr : List Ev),
      EvalT (Fintype.card V) (oracleOf G) prog 213 (argsEnv (genArgs G U ord v u)) genKidBody
        (encLL Ks) k tr ∧
      (∀ K, K ∈ Ks ↔ ∃ P, Obtained G U ord u P ∧ K = sortSet P) ∧
      cnt (Ev.call 212 16) tr ≤ 2 * (Fintype.card V + 1) ^ paperL ∧
      (∀ pre post : List Ev, tr = pre ++ Ev.call 212 16 :: post →
        ∃ (vs : List (Val V (Fintype.card V))) (w : Val V (Fintype.card V)) (k' : ℕ)
          (tr' post' : List Ev),
          SubRun (Fintype.card V) (oracleOf G) prog 212 16 vs w k' tr' 213
            (argsEnv (genArgs G U ord v u)) genKidBody pre ∧ post = tr' ++ post') ∧
      (∀ (vs : List (Val V (Fintype.card V))) (w : Val V (Fintype.card V)) (k' : ℕ)
          (tr' pre : List Ev),
        SubRun (Fintype.card V) (oracleOf G) prog 212 16 vs w k' tr' 213
          (argsEnv (genArgs G U ord v u)) genKidBody pre →
        (∃ post, tr = pre ++ Ev.call 212 16 :: (tr' ++ post)) ∧
        ∃ (cand : List V) (acc Ks1 rest : List (List V)) (P : Finset V),
          vs = [encL cand, encLL acc] ∧
          assocL (oracleOf G) v [] (tT G U ord) = Ks1 ++ sortSet P :: rest ∧
          Obtained G U ord v P ∧
          ((cand = sortSet (projection G U ord u P ∅) ∧
              acc = genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 []) ∨
            (v ∉ P ∧ cand = sortSet (projection G U ord u P {v}) ∧
              acc = insQ (oracleOf G)
                (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])
                (sortSet (projection G U ord u P ∅)))) ∧
          acc.Nodup ∧ (∀ K', K' ∈ acc → ∃ P', Obtained G U ord u P' ∧ K' = sortSet P') ∧
          cnt (Ev.call 16 15) tr' ≤ acc.length ∧ acc.length ≤ (Fintype.card V + 1) ^ paperL) ∧
      ∀ (Ks1 rest : List (List V)) (P : Finset V),
        assocL (oracleOf G) v [] (tT G U ord) = Ks1 ++ sortSet P :: rest →
        (∃ (w : Val V (Fintype.card V)) (k' : ℕ) (tr' pre : List Ev),
          SubRun (Fintype.card V) (oracleOf G) prog 212 16
            [encL (sortSet (projection G U ord u P ∅)),
              encLL (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])] w k' tr' 213
            (argsEnv (genArgs G U ord v u)) genKidBody pre) ∧
        (v ∉ P → ∃ (w : Val V (Fintype.card V)) (k' : ℕ) (tr' pre : List Ev),
          SubRun (Fintype.card V) (oracleOf G) prog 212 16
            [encL (sortSet (projection G U ord u P {v})),
              encLL (insQ (oracleOf G)
                (genKidL (oracleOf G) (sortSet (subtreeSet G ord u)) v Ks1 [])
                (sortSet (projection G U ord u P ∅)))] w k' tr' 213
            (argsEnv (genArgs G U ord v u)) genKidBody pre)

/-- paper.tex 1899, second pass, per edge of the forest: for an ordering `ord` of `U` without
repetitions with `α(B_v) ≤ L` for every `v ∈ U`, at every node `nd = (v, D_v, children)` of the forest,
for the run of function 219 of `secondPassSearches` (the rows of the table at `v`), every run of it
with the arguments of the invocations (`EvalA`) has the events of that run; every search in a table
in it (call of function 291 by function 217) is made by the invocation of function 217 for a child
`u` of `v` and searches `P_u(E)`, for `P` obtained at `v` and `E = ∅` or `{v}`, in the rows of `u`
(the table of `u` among the tables of the later vertices); for every child `u` these lookups
(`childLookups u`) number exactly the stored sets at `v` plus those not containing `v` (the pairs
`(P, E)` with `E ⊆ {v} \ P`), so at most `2 (n+1)^L`; summed over the children they give all calls
of function 291 by function 217 in the run. -/
def secondPassSearchesPerChild : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (ord : List V), ord.Nodup → ord.toFinset = U →
    (∀ v, v ∈ U → alpha G (boundarySet G U ord v) ≤ paperL) →
    ∀ (npre t : List (V × List V × List V)) (nd : V × List V × List V),
      tF G U ord = npre ++ nd :: t → ∃ (k : ℕ) (tr : List Ev),
        EvalT (Fintype.card V) (oracleOf G) prog 219 (argsEnv (rowsArgs G U A ord t nd))
          rowsForBody (encRowsN (assocL (oracleOf G) nd.1 [] (tVT G U A ord))) k tr ∧
        (∃ trA : List (EvA V (Fintype.card V)),
          EvalA (Fintype.card V) (oracleOf G) prog 219 (rowsArgs G U A ord t nd)
            (argsEnv (rowsArgs G U A ord t nd)) rowsForBody
            (encRowsN (assocL (oracleOf G) nd.1 [] (tVT G U A ord))) k trA) ∧
        ∀ (r : Val V (Fintype.card V)) (k' : ℕ) (trA : List (EvA V (Fintype.card V))),
          EvalA (Fintype.card V) (oracleOf G) prog 219 (rowsArgs G U A ord t nd)
            (argsEnv (rowsArgs G U A ord t nd)) rowsForBody r k' trA →
          trA.map EvA.ev = tr ∧
          (∀ x, x ∈ trA → x.ev = Ev.call 217 291 → ∃ u, u ∈ children G ord nd.1 ∧
            firstKid x.inv = some u ∧ ∃ P, Obtained G U ord nd.1 P ∧ ∃ E : Finset V,
              (E = ∅ ∨ E = {nd.1}) ∧
              x.callArgs = [encL (sortSet (projection G U ord u P E)),
                encRowsN (assocL (oracleOf G) u []
                  (backwardL (oracleOf G) (tF G U ord) (tT G U ord) (sortSet A) t))]) ∧
          (∀ u, u ∈ children G ord nd.1 →
            childLookups u trA = (assocL (oracleOf G) nd.1 [] (tT G U ord)).length +
              ((assocL (oracleOf G) nd.1 [] (tT G U ord)).filter (fun K => nd.1 ∉ K)).length ∧
            childLookups u trA ≤ 2 * (Fintype.card V + 1) ^ paperL) ∧
          ∑ u ∈ children G ord nd.1, childLookups u trA = cnt (Ev.call 217 291) tr

end EHFPaper.CostStatementB
