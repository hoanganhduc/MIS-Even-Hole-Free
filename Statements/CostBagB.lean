import Statements.CostBag
import Statements.CostCountB

/-!
# The subsets tried by the enumeration of a bag, read from the call arguments (paper.tex 323-324)

The events of `bagEnumeration` (`CostBag`) record no arguments, so they count the calls of
function 3 by function 2 of `bagProg` without saying which subset each call receives. The run
with data (`EvalD` of `CostCountB`) records them: `trialArg` reads the first argument of such a
call, the list that function 3 tests. Statement: `CostStatement.bagTrialArguments`;
`bag_trials_three` works out the bag `[0, 1, 2]` with `b = 2`.
-/

namespace EHFPaper.CostBagB

open EHFInterfaces EHFPaper.Lang EHFPaper.CostBag EHFPaper.CostCountB

/-- The first argument (variable 0 of the callee, `Val.nil` if there is none) of an event that is a
call of function 3 by function 2; nothing for every other event. -/
def trialArg {ι : Type} {n : ℕ} : EvD ι n → Option (Val ι n)
  | .call g f vals => if g = 2 ∧ f = 3 then some (vals.getD 0 Val.nil) else none
  | .adj _ _ _ => none
  | .cmp _ _ _ => none

end EHFPaper.CostBagB

namespace EHFPaper.CostStatement

open EHFInterfaces EHFPaper.Lang EHFPaper.CostBag EHFPaper.CostCountB EHFPaper.CostBagB

/-- paper.tex 323-324: the subsets that the enumeration hands to its independence test are exactly
the subsets of the bag with at most `b` vertices, each once. For every graph, bag list `Bl`
without repetition and `b`, the run with data of function 4 of `bagProg` is unique, its events
erase to those of the unique run with events (the run of `bagEnumeration`), and the first
arguments of its calls of function 3 by function 2, in order and one per call (`trialArg`), are
the lists `trials`: each has distinct vertices of `Bl`, in the reverse of their order in `Bl`, at
most `b` of them; their sets are distinct and are exactly the subsets of `Bl` with at most `b`
vertices; the output is the independent ones. Reading: a subset is tried when it is the first
argument of a call of the test (function 3) by the enumeration (function 2). -/
def bagTrialArguments : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Bl : List V) (b : ℕ), Bl.Nodup →
    ∃ (trials out : List (List V)) (k : ℕ) (T : List (EvD V (Fintype.card V))),
      EvalD (Fintype.card V) (oracleOf G) bagProg 4
        (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) (encLL out) k T ∧
      (∀ (v : Val V (Fintype.card V)) (k' : ℕ) (T' : List (EvD V (Fintype.card V))),
        EvalD (Fintype.card V) (oracleOf G) bagProg 4
          (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) v k' T' →
        v = encLL out ∧ k' = k ∧ T' = T) ∧
      EvalT (Fintype.card V) (oracleOf G) bagProg 4
        (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) (encLL out) k
        (T.map EvD.erase) ∧
      (∀ (v : Val V (Fintype.card V)) (k' : ℕ) (tr : List Ev),
        EvalT (Fintype.card V) (oracleOf G) bagProg 4
          (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) v k' tr →
        v = encLL out ∧ k' = k ∧ tr = T.map EvD.erase) ∧
      T.filterMap trialArg = trials.map encL ∧
      (T.filterMap trialArg).length = cnt (Ev.call 2 3) (T.map EvD.erase) ∧
      (∀ l ∈ trials, l.Nodup ∧ (∀ x ∈ l, x ∈ Bl) ∧ l.length ≤ b ∧ l.reverse.Sublist Bl) ∧
      (trials.map List.toFinset).Nodup ∧
      (∀ S : Finset V, S ∈ trials.map List.toFinset ↔ S ⊆ Bl.toFinset ∧ S.card ≤ b) ∧
      (∀ l : List V, l ∈ out ↔ l ∈ trials ∧ Independent G l.toFinset)

end EHFPaper.CostStatement

namespace EHFPaper.CostBagB

open EHFInterfaces EHFPaper.Lang EHFPaper.CostBag EHFPaper.CostCountB

theorem trialArg_call {ι : Type} {n : ℕ} (g f : ℕ) (vals : List (Val ι n)) :
    trialArg (EvD.call g f vals) =
      if g = 2 ∧ f = 3 then some (vals.getD 0 Val.nil) else none := rfl

theorem trialArg_23 {ι : Type} {n : ℕ} (vals : List (Val ι n)) :
    trialArg (EvD.call 2 3 vals) = some (vals.getD 0 Val.nil) :=
  (trialArg_call 2 3 vals).trans (if_pos (⟨rfl, rfl⟩ : (2 : ℕ) = 2 ∧ (3 : ℕ) = 3))

theorem trialArg_ne {ι : Type} {n : ℕ} (g f : ℕ) (vals : List (Val ι n)) (h : f ≠ 3) :
    trialArg (EvD.call g f vals) = none :=
  (trialArg_call g f vals).trans (if_neg (fun e : g = 2 ∧ f = 3 => h e.2))

/-- One entry per call of function 3 by function 2. -/
theorem trialArg_length {ι : Type} {n : ℕ} : ∀ T : List (EvD ι n),
    (T.filterMap trialArg).length = cnt (Ev.call 2 3) (T.map EvD.erase)
  | [] => rfl
  | x :: T => by
    rw [List.map_cons, cnt_cons, ← trialArg_length T]
    cases x with
    | call g f vals =>
      by_cases h : g = 2 ∧ f = 3
      · obtain ⟨rfl, rfl⟩ := h
        rw [List.filterMap_cons_some (trialArg_23 vals), List.length_cons,
          if_pos (erase_call 2 3 vals)]
        omega
      · have ne : ¬ (EvD.call g f vals).erase = Ev.call 2 3 := fun e => h (Ev.call.inj e)
        rw [List.filterMap_cons_none ((trialArg_call g f vals).trans (if_neg h)), if_neg ne,
          Nat.zero_add]
    | adj g a b =>
      have ne : ¬ (EvD.adj g a b : EvD ι n).erase = Ev.call 2 3 := fun e => by
        have e' : Ev.adj g = Ev.call 2 3 := e
        cases e'
      rw [List.filterMap_cons_none (rfl : trialArg (EvD.adj g a b : EvD ι n) = none), if_neg ne,
        Nat.zero_add]
    | cmp g a b =>
      have ne : ¬ (EvD.cmp g a b : EvD ι n).erase = Ev.call 2 3 := fun e => by
        have e' : Ev.cmp g = Ev.call 2 3 := e
        cases e'
      rw [List.filterMap_cons_none (rfl : trialArg (EvD.cmp g a b : EvD ι n) = none), if_neg ne,
        Nat.zero_add]

/-- A subset handed over is `ch` after the reverse of a sublist of `xs` with at most `|cl|`
members. -/
theorem bag_leaves_sub {ι : Type} : ∀ (cl : List Unit) (xs ch l : List ι),
    l ∈ bagLeaves cl xs ch → ∃ s : List ι, s.Sublist xs ∧ s.length ≤ cl.length ∧ l = s.reverse ++ ch
  | [], xs, ch, l, h => by
    rw [bag_leaves_nil, List.mem_singleton] at h
    exact ⟨[], List.nil_sublist xs, Nat.zero_le _, h.trans rfl⟩
  | _ :: cl, [], ch, l, h => by
    have h' : l ∈ [ch] := h
    rw [List.mem_singleton] at h'
    exact ⟨[], List.nil_sublist _, Nat.zero_le _, h'.trans rfl⟩
  | k :: cl, a :: t, ch, l, h => by
    have h' : l ∈ bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch) := h
    rcases List.mem_append.mp h' with h1 | h1
    · obtain ⟨s, hs, hl, e⟩ := bag_leaves_sub (k :: cl) t ch l h1
      exact ⟨s, hs.cons a, hl, e⟩
    · obtain ⟨s, hs, hl, e⟩ := bag_leaves_sub cl t (a :: ch) l h1
      refine ⟨a :: s, hs.cons_cons a, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [e, List.reverse_cons, List.append_assoc, List.singleton_append]

section Runs

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 3 with data: no call of function 3 by function 2. -/
theorem bag_try_specD (ch : List ι) (acc : List (List ι)) : ∃ c T,
    EvalD n o bagProg 3 (argsEnv [encL ch, encLL acc]) bagTryBody (encLL (bagTryL o ch acc)) c T ∧
      T.filterMap trialArg = [] := by
  obtain ⟨c, tr, ht, _, h0⟩ := bag_try_specT n o ch acc
  obtain ⟨T, hT, eT⟩ := liftD ht
  refine ⟨c, T, hT, List.eq_nil_of_length_eq_zero ?_⟩
  rw [trialArg_length, eT, h0]

/-- Function 2 with data: the first arguments of its calls of function 3 are the subsets of
`bagLeaves`, in reverse order. -/
theorem bag_enum_specD : ∀ (cl : List Unit) (xs ch : List ι) (acc : List (List ι)), ∃ c T,
    EvalD n o bagProg 2 (argsEnv [encU cl, encL xs, encL ch, encLL acc]) bagEnumBody
      (encLL (bagEnumL o cl xs ch acc)) c T ∧
    T.filterMap trialArg = (bagLeaves cl xs ch).reverse.map encL
  | [], xs, ch, acc => by
    obtain ⟨c1, T1, h1, z1⟩ := bag_try_specD n o ch acc
    rw [bag_enum_nil, bag_leaves_nil]
    refine ⟨_, _, EvalD.caseNil rfl
      (EvalD.letC (vals := [encL ch, encLL acc]) rfl h1 (EvalD.ret rfl)), ?_⟩
    rw [List.append_nil, List.filterMap_cons_some (trialArg_23 _), z1] <;> rfl
  | k :: cl, [], ch, acc => by
    obtain ⟨c1, T1, h1, z1⟩ := bag_try_specD n o ch acc
    have e1 : bagEnumL o (k :: cl) [] ch acc = bagTryL o ch acc := rfl
    have e2 : bagLeaves (k :: cl) ([] : List ι) ch = [ch] := rfl
    rw [e1, e2]
    refine ⟨_, _, EvalD.caseCons (a := Val.nil) (b := encU cl) rfl
      (EvalD.caseNil rfl (EvalD.letC (vals := [encL ch, encLL acc]) rfl h1 (EvalD.ret rfl))),
      ?_⟩
    rw [List.append_nil, List.filterMap_cons_some (trialArg_23 _), z1] <;> rfl
  | k :: cl, a :: t, ch, acc => by
    obtain ⟨c1, T1, h1, n1⟩ := bag_enum_specD cl t (a :: ch) acc
    obtain ⟨c2, T2, h2, n2⟩ := bag_enum_specD (k :: cl) t ch (bagEnumL o cl t (a :: ch) acc)
    refine ⟨_, _, EvalD.caseCons (a := Val.nil) (b := encU cl) rfl
      (EvalD.caseCons (a := Val.vtx a) (b := encL t) rfl
        (EvalD.letA (w := encL (a :: ch)) rfl
          (EvalD.letC (vals := [encU cl, encL t, encL (a :: ch), encLL acc]) rfl h1
            (EvalD.letC (vals := [encU (k :: cl), encL t, encL ch,
                encLL (bagEnumL o cl t (a :: ch) acc)]) rfl h2 (EvalD.ret rfl))))), ?_⟩
    show List.filterMap trialArg ([] ++ EvD.call 2 2 [encU cl, encL t, encL (a :: ch), encLL acc] ::
        (T1 ++ EvD.call 2 2 [encU (k :: cl), encL t, encL ch,
          encLL (bagEnumL o cl t (a :: ch) acc)] :: (T2 ++ []))) = _
    rw [List.nil_append, List.append_nil, List.filterMap_cons_none (trialArg_ne 2 2 _ (by decide)),
      List.filterMap_append, List.filterMap_cons_none (trialArg_ne 2 2 _ (by decide)), n1, n2,
      show bagLeaves (k :: cl) (a :: t) ch = bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch)
        from rfl, List.reverse_append, List.map_append]

/-- Function 4 with data. -/
theorem bag_specD (Bl : List ι) (b : ℕ) : ∃ c T,
    EvalD n o bagProg 4 (argsEnv [encL Bl, encU (List.replicate b ())]) bagBody
      (encLL (bagEnumL o (List.replicate b ()) Bl [] [])) c T ∧
    T.filterMap trialArg = (bagLeaves (List.replicate b ()) Bl []).reverse.map encL := by
  obtain ⟨c, T, h, hT⟩ := bag_enum_specD n o (List.replicate b ()) Bl [] []
  refine ⟨_, _, EvalD.letA (w := Val.nil) rfl
    (EvalD.letC (vals := [encU (List.replicate b ()), encL Bl, encL ([] : List ι),
      encLL ([] : List (List ι))]) rfl h (EvalD.ret rfl)), ?_⟩
  show List.filterMap trialArg ([] ++ EvD.call 4 2 [encU (List.replicate b ()), encL Bl,
    encL ([] : List ι), encLL ([] : List (List ι))] :: (T ++ [])) = _
  rw [List.nil_append, List.append_nil, List.filterMap_cons_none (trialArg_ne 4 2 _ (by decide)),
    hT]

end Runs

/-- paper.tex 323-324. -/
theorem bagTrialArguments_holds : CostStatement.bagTrialArguments := by
  intro V _ _ G _ Bl b hnd
  obtain ⟨c, T, hrun, hT⟩ := bag_specD (Fintype.card V) (oracleOf G) Bl b
  have heq := bag_enum_eq (oracleOf G) (List.replicate b ()) Bl [] []
  rw [List.append_nil] at heq
  refine ⟨(bagLeaves (List.replicate b ()) Bl []).reverse,
    bagEnumL (oracleOf G) (List.replicate b ()) Bl [] [], c, T, hrun, fun v k' T' h' => ?_,
    hrun.toEvalT, fun v k' tr h' => ?_, hT, trialArg_length T, fun l hl => ?_, ?_,
    fun S => ?_, fun l => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hrun.det h'
    exact ⟨e1.symm, e2.symm, e3.symm⟩
  · obtain ⟨e1, e2, e3⟩ := hrun.toEvalT.det h'
    exact ⟨e1.symm, e2.symm, e3.symm⟩
  · obtain ⟨s, hs, hlen, e⟩ :=
      bag_leaves_sub (List.replicate b ()) Bl [] l (List.mem_reverse.mp hl)
    rw [List.append_nil] at e
    rw [List.length_replicate] at hlen
    subst e
    refine ⟨List.nodup_reverse.mpr (hnd.sublist hs),
      fun x hx => hs.subset (List.mem_reverse.mp hx), ?_, ?_⟩
    · rw [List.length_reverse]
      exact hlen
    · rw [List.reverse_reverse]
      exact hs
  · rw [List.map_reverse, List.nodup_reverse]
    exact (bag_leaves_nodup (List.replicate b ()) Bl [] hnd List.nodup_nil
      (fun _ _ h => List.not_mem_nil h)).2
  · rw [List.map_reverse, List.mem_reverse, bag_leaves_mem, List.length_replicate]
    constructor
    · rintro ⟨S', hS, hc, rfl⟩
      rw [List.toFinset_nil, Finset.union_empty]
      exact ⟨hS, hc⟩
    · rintro ⟨hS, hc⟩
      exact ⟨S, hS, hc, by rw [List.toFinset_nil, Finset.union_empty]⟩
  · rw [heq, List.mem_filter, bag_indep_iff G, List.mem_reverse]

/-- An example for paper.tex 323-324: for every graph on `Fin 3`, the bag `[0, 1, 2]` and `b = 2`,
in every run with data of function 4 of `bagProg` the first arguments of the calls of function 3
by function 2 decode to `[[1, 0], [2, 0], [0], [2, 1], [1], [2], []]`; hence no list `trials`
with these arguments contains `[0, 0, 1]`. -/
theorem bag_trials_three (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (v : Val (Fin 3) (Fintype.card (Fin 3))) (k : ℕ)
    (T : List (EvD (Fin 3) (Fintype.card (Fin 3))))
    (h : EvalD (Fintype.card (Fin 3)) (oracleOf G) bagProg 4
      (argsEnv [encL [0, 1, 2], encU (List.replicate 2 ())]) (bagProg 4) v k T) :
    T.filterMap trialArg =
        ([[1, 0], [2, 0], [0], [2, 1], [1], [2], []] : List (List (Fin 3))).map encL ∧
      ∀ trials : List (List (Fin 3)), T.filterMap trialArg = trials.map encL →
        [0, 0, 1] ∉ trials := by
  obtain ⟨c, T0, h0, hT0⟩ := bag_specD (Fintype.card (Fin 3)) (oracleOf G) [0, 1, 2] 2
  obtain ⟨_, _, e3⟩ := h0.det h
  subst e3
  have e : (bagLeaves (List.replicate 2 ()) ([0, 1, 2] : List (Fin 3)) []).reverse =
      [[1, 0], [2, 0], [0], [2, 1], [1], [2], []] := by decide
  rw [e] at hT0
  refine ⟨hT0, fun trials ht hm => ?_⟩
  have inj : Function.Injective
      (List.map (encL : List (Fin 3) → Val (Fin 3) (Fintype.card (Fin 3)))) :=
    List.map_injective_iff.mpr (fun x y hxy => encL_inj x y hxy)
  have ht2 := inj (hT0.symm.trans ht)
  rw [← ht2] at hm
  exact absurd hm (by decide)

end EHFPaper.CostBagB
