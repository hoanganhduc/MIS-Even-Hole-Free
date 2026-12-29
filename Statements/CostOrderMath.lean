import Statements.CostOrder

/-!
# Operation count of sec:time: the ordering procedure computes `OrderRun` or fails

For the oracle of a graph, the list functions of `CostOrder` are related to the definitions of
`PaperDefs`: function 302 computes `chooseBlock`, function 306 follows the rounds of the
procedure of paper.tex 974-986. The result of function 307 on the list of `U` is either an
ordering with `ProcedureOrder G U ord`, or failure, and then the procedure has a run that
appends some vertices and ends at a pair whose set is exhausted and for which `chooseBlock`
finds nothing (`OrderFails`). A failing run excludes a successful one, and it makes at most
`|U|` searches, the failed one included. `procB_le` is the bound of paper.tex 1828 with
constants.
-/

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- Sec. 3.2, paper.tex 979-981: the ordering procedure on `H = G[U]`, started with the list
`q` of pairs, appends the vertices `pre`, then stops with failure: the first pair `(C, T)` has
`C ∩ T = ∅` and the search for a new set fails. `s` is the number of searches made, the failed
one included. -/
inductive OrderFails {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    List (Finset V × Finset V) → List V → ℕ → Prop
  | here {C T : Finset V} {rest : List (Finset V × Finset V)}
      (miss : C ∩ T = ∅) (fail : chooseBlock G U C = none) :
      OrderFails G U ((C, T) :: rest) [] 1
  | keep {C T : Finset V} {rest : List (Finset V × Finset V)} {pre : List V} {s : ℕ}
      (meet : (C ∩ T).Nonempty)
      (later : OrderFails G U
        (queueWith (scanPieces G (C.erase ((C ∩ T).min' meet))) T ++ rest) pre s) :
      OrderFails G U ((C, T) :: rest) ((C ∩ T).min' meet :: pre) s
  | fresh {C T T' : Finset V} {rest : List (Finset V × Finset V)} {pre : List V} {s : ℕ}
      (miss : C ∩ T = ∅) (found : chooseBlock G U C = some T')
      (meet : (C ∩ T').Nonempty)
      (later : OrderFails G U
        (queueWith (scanPieces G (C.erase ((C ∩ T').min' meet))) T' ++ rest) pre s) :
      OrderFails G U ((C, T) :: rest) ((C ∩ T').min' meet :: pre) (s + 1)

namespace Lang

/-! ## Arithmetic: the closed form of the bound -/

theorem procB_closed_aux (k N SB c6 SC : ℕ)
    (hs : SB ≤ c6 * (N + 1) ^ 6 + SC * ((N + 1) ^ (k + 1) * (N + 1) ^ (2 * k))) :
    N * (66 * (N * N) + 125 * N + 110 + SB) + 31 * (N * N) + 70 * N + 30 ≤
      (c6 + 195) * (N + 1) ^ 7 + SC * ((N + 1) ^ (k + 2) * (N + 1) ^ (2 * k)) := by
  have sq : (N + 1) ^ 2 = N * N + 2 * N + 1 := by ring
  have p26 : (N + 1) ^ 2 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have p67 : (N + 1) ^ 6 ≤ (N + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have x1 : (c6 + 125) * (N + 1) ^ 6 = c6 * (N + 1) ^ 6 + 125 * (N + 1) ^ 6 := by ring
  have r : 66 * (N * N) + 125 * N + 110 + SB ≤
      (c6 + 125) * (N + 1) ^ 6 + SC * ((N + 1) ^ (k + 1) * (N + 1) ^ (2 * k)) := by omega
  have h2 := Nat.mul_le_mul (show N ≤ N + 1 by omega) r
  have e : (N + 1) * ((c6 + 125) * (N + 1) ^ 6 +
      SC * ((N + 1) ^ (k + 1) * (N + 1) ^ (2 * k))) =
      (c6 + 125) * (N + 1) ^ 7 + SC * ((N + 1) ^ (k + 2) * (N + 1) ^ (2 * k)) := by ring
  have t7 : 70 * (N + 1) ^ 2 ≤ 70 * (N + 1) ^ 7 := Nat.mul_le_mul_left _ (p26.trans p67)
  have e2 : (c6 + 195) * (N + 1) ^ 7 = (c6 + 125) * (N + 1) ^ 7 + 70 * (N + 1) ^ 7 := by ring
  omega

theorem roundB_eq (N : ℕ) : roundB N = 66 * (N * N) + 125 * N + 110 + sepB N N := by
  unfold roundB blockB advB
  omega

/-- paper.tex 1828 with constants: the ordering procedure on `N` vertices takes at most
`(6K + 20519) (N+1)^7 + sepC K (N+1)^(K+2) (N+1)^(2K)` steps, `K = 10074`. -/
theorem procB_le (N : ℕ) :
    procB N ≤ (6 * 10074 + 20324 + 195) * (N + 1) ^ 7 +
      sepC 10074 * ((N + 1) ^ (10074 + 2) * (N + 1) ^ (2 * 10074)) := by
  unfold procB
  rw [roundB_eq]
  exact procB_closed_aux 10074 N (sepB N N) (6 * 10074 + 20324) (sepC 10074)
    (sepB_le N N (Nat.le_refl _))

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Lists in the fixed order -/

theorem mem_sortSet {S : Finset V} {x : V} : x ∈ sortSet S ↔ x ∈ S := Finset.mem_sort (· ≤ ·)

theorem sortSet_empty : sortSet (∅ : Finset V) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  exact absurd (mem_sortSet.mp hx) (Finset.notMem_empty x)

theorem sortSet_filter (S : Finset V) (p : V → Bool) (R : Finset V)
    (h : ∀ x, x ∈ R ↔ x ∈ S ∧ p x = true) : (sortSet S).filter p = sortSet R := by
  have e := sortSet_of_sublist (S := S) (l := (sortSet S).filter p) List.filter_sublist
  rw [e]
  congr 1
  ext x
  rw [List.mem_toFinset, List.mem_filter, h x, mem_sortSet]

/-- The first member of the list of a nonempty set is its least element. -/
theorem sortSet_head (S : Finset V) (ne : S.Nonempty) : ∃ w, sortSet S = S.min' ne :: w := by
  cases hs : sortSet S with
  | nil =>
    obtain ⟨x, hx⟩ := ne
    have := mem_sortSet.mpr hx
    rw [hs] at this
    exact absurd this (by simp)
  | cons a w =>
    have pw : (sortSet S).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    rw [hs] at pw
    have least := (List.pairwise_cons.mp pw).1
    have aS : a ∈ S := mem_sortSet.mp (by rw [hs]; exact List.mem_cons_self)
    have low : ∀ y ∈ S, a ≤ y := by
      intro y hy
      have my := mem_sortSet.mpr hy
      rw [hs] at my
      rcases List.mem_cons.mp my with e | e
      · rw [e]
      · exact least y e
    have e : a = S.min' ne := le_antisymm (Finset.le_min' S ne a low) (Finset.min'_le S a aS)
    exact ⟨w, by rw [e]⟩

theorem filter_inter (S T : Finset V) :
    (sortSet S).filter (memQ (oracleOf G) (sortSet T)) = sortSet (S ∩ T) := by
  apply sortSet_filter
  intro x
  rw [Finset.mem_inter, memQ_oracle, decide_eq_true_iff, mem_sortSet]

theorem filter_erase (C : Finset V) (v : V) :
    (sortSet C).filter (nmemQ (oracleOf G) [v]) = sortSet (C.erase v) := by
  apply sortSet_filter
  intro x
  rw [Finset.mem_erase]
  unfold nmemQ
  rw [memQ_oracle]
  simp [and_comm]

theorem anyAdjQ_oracle (x : V) : ∀ (l : List V),
    anyAdjQ (oracleOf G) x l = true ↔ ∃ z ∈ l, G.Adj x z
  | [] => by simp [anyAdjQ]
  | a :: t => by
    have ih := anyAdjQ_oracle x t
    simp [anyAdjQ, ih, oracleOf_adj]

theorem rimL_oracle (U D : Finset V) :
    rimL (oracleOf G) (sortSet U) (sortSet D) = sortSet (rim G U D) := by
  apply sortSet_filter
  intro x
  unfold rimQ
  rw [Bool.and_eq_true, anyAdjQ_oracle, memQ_oracle]
  unfold rim
  rw [Finset.mem_inter, mem_setNbhd G]
  constructor
  · rintro ⟨xU, xD, z, zD, edge⟩
    refine ⟨xU, ?_, z, mem_sortSet.mpr zD, edge.symm⟩
    simp [mem_sortSet, xD]
  · rintro ⟨xU, xD, z, zD, edge⟩
    refine ⟨xU, ?_, z, mem_sortSet.mp zD, edge.symm⟩
    intro h
    simp [mem_sortSet, h] at xD

theorem retainL_oracle (D Z : Finset V) :
    retainL (sortSet D) ((sortSet D).filter (memQ (oracleOf G) (sortSet Z))) =
      sortSet (retainBlock D Z) := by
  rw [filter_inter]
  unfold retainBlock
  by_cases ne : (D ∩ Z).Nonempty
  · rw [if_pos ne]
    obtain ⟨w, hw⟩ := sortSet_head (D ∩ Z) ne
    rw [hw] <;> rfl
  · rw [if_neg ne]
    have e : D ∩ Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    rw [e, sortSet_empty]
    by_cases hD : D.Nonempty
    · rw [dif_pos hD]
      obtain ⟨w, hw⟩ := sortSet_head D hD
      rw [hw]
      show [D.min' hD] = sortSet {D.min' hD}
      simp [sortSet]
    · rw [dif_neg hD]
      have e' : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      rw [e', sortSet_empty] <;> rfl

/-- Function 302 computes `chooseBlock` (paper.tex 960-970). -/
theorem blockL_oracle (U D : Finset V) (sub : D ⊆ U) :
    blockL (oracleOf G) (sortSet U) (sortSet D) = (chooseBlock G U D).map sortSet := by
  have eJ : (sortSet U).filter (memQ (oracleOf G) (sortSet D ++ sortSet (rim G U D))) =
      sortSet (D ∪ rim G U D) := by
    apply sortSet_filter
    intro x
    rw [Finset.mem_union, memQ_oracle, decide_eq_true_iff, List.mem_append, mem_sortSet,
      mem_sortSet]
    constructor
    · rintro (h | h)
      · exact ⟨sub h, Or.inl h⟩
      · exact ⟨(Finset.mem_inter.mp h).1, Or.inr h⟩
    · rintro ⟨_, h⟩
      exact h
  have eB : (sortSet (rim G U D)).toFinset = rim G U D := by simp [sortSet]
  unfold blockL chooseBlock
  rw [rimL_oracle, eJ, sepL_eq, eB]
  cases search G (D ∪ rim G U D) (rim G U D) with
  | none => rfl
  | some Z =>
    show some (retainL (sortSet D) ((sortSet D).filter (memQ (oracleOf G) (sortSet Z)))) =
      some (sortSet (retainBlock D Z))
    rw [retainL_oracle]

/-! ## The components in order of least label -/

/-- Function 21 lists the components of a sorted list in the order of `scanPieces`. -/
theorem comps_scan : ∀ (clock rem : List V), rem.Pairwise (· < ·) →
    rem.length ≤ clock.length →
    (compsL (oracleOf G) clock rem).map List.toFinset = scanPieces G rem.toFinset
  | [], rem, _, hl => by
    have e : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    subst e
    rw [List.toFinset_nil, EHFStack.scanPieces_empty] <;> rfl
  | k :: cl, [], _, _ => by
    rw [List.toFinset_nil, EHFStack.scanPieces_empty] <;> rfl
  | k :: cl, v :: t, pw, hl => by
    have nd : (v :: t).Nodup := pw.imp (fun h => ne_of_lt h)
    have hvE : v ∈ (v :: t).toFinset := List.mem_toFinset.mpr List.mem_cons_self
    have hvt : v ∉ t := (List.nodup_cons.mp nd).1
    have ndt : t.Nodup := (List.nodup_cons.mp nd).2
    have init : SearchInv G (v :: t).toFinset (region G (v :: t).toFinset v) (fun w => w = v)
        (v :: t).length [v] t [] := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        have e : w = v := by simpa using hw
        rw [e]
        exact region_self G hvE
      · intro w hw
        simp at hw
      · intro w hw
        rcases List.mem_cons.mp (List.mem_toFinset.mp hw) with h1 | h1
        · exact Or.inl (by rw [h1]; exact List.mem_cons_self)
        · exact Or.inr (Or.inl h1)
      · intro w hw
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ hw)
      · intro w hw
        simp at hw
      · intro w _ pw
        exact Or.inl (by rw [pw]; exact List.mem_cons_self)
      · simp only [List.length_cons, List.length_nil]
        omega
    obtain ⟨m1, m2, sub⟩ := searchL_math G (E := (v :: t).toFinset)
      (R := region G (v :: t).toFinset v) (P := fun w => w = v) (N := (v :: t).length)
      (fun a ha b hb ab => region_step G ha hb ab)
      (fun A hA cl' => region_sub_of_closed G hvE (hA v hvE rfl) cl')
      (v :: t) [v] t [] init
      (fun w hw => ⟨fun h => hvt (by
        have e : w = v := by simpa using h
        rw [← e]
        exact hw), by simp⟩)
      (by simp only [List.length_cons, List.length_nil]; omega)
    have nd2 : (searchL (oracleOf G) (v :: t) [v] t []).2.Nodup := ndt.sublist sub
    have len2 : (searchL (oracleOf G) (v :: t) [v] t []).2.length ≤ cl.length := by
      have j := sub.length_le
      simp only [List.length_cons] at hl
      omega
    have e1 : (searchL (oracleOf G) (v :: t) [v] t []).1.toFinset =
        region G (v :: t).toFinset v := by
      ext w
      rw [List.mem_toFinset]
      exact m1 w
    have e2 : (searchL (oracleOf G) (v :: t) [v] t []).2.toFinset =
        (v :: t).toFinset \ region G (v :: t).toFinset v := by
      ext w
      rw [List.mem_toFinset, Finset.mem_sdiff]
      exact m2 w
    have pw2 : (searchL (oracleOf G) (v :: t) [v] t []).2.Pairwise (· < ·) :=
      (List.pairwise_cons.mp pw).2.sublist sub
    have ih := comps_scan cl (searchL (oracleOf G) (v :: t) [v] t []).2 pw2 len2
    have least : ∀ x ∈ (v :: t).toFinset, v ≤ x := by
      intro x hx
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with e | e
      · rw [e]
      · exact le_of_lt ((List.pairwise_cons.mp pw).1 x e)
    have head := EHFStack.scanPieces_head G (v :: t).toFinset v hvE least
    rw [scanComponent_eq G hvE] at head
    have ih' : (compsL (oracleOf G) cl (searchL (oracleOf G) (v :: t) [v] t []).2).map
        List.toFinset =
        scanPieces G ((v :: t).toFinset \ region G (v :: t).toFinset v) := by
      rw [← e2]
      exact ih
    rw [head, ← ih', ← e1] <;> rfl

theorem sortEach_oracle (S : Finset V) :
    sortEachL (oracleOf G) (sortSet S) (compsL (oracleOf G) (sortSet S) (sortSet S)) =
      (scanPieces G S).map sortSet := by
  have nd : (sortSet S).Nodup := Finset.sort_nodup S (· ≤ ·)
  have pw : (sortSet S).Pairwise (· < ·) := by
    have le : (sortSet S).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    exact (le.and nd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have eS : (sortSet S).toFinset = S := by simp [sortSet]
  have scan := comps_scan G (sortSet S) (sortSet S) pw (Nat.le_refl _)
  rw [eS] at scan
  have pieces := comps_pieces G (sortSet S) (sortSet S) nd (Nat.le_refl _)
  rw [← scan, List.map_map]
  unfold sortEachL
  apply List.map_congr_left
  intro R hR
  have sub : R.toFinset ⊆ S := by
    have p := (pieces R.toFinset).mpr ⟨R, hR, rfl⟩
    rw [eS] at p
    exact p.1
  show (sortSet S).filter (memQ (oracleOf G) R) = sortSet R.toFinset
  apply sortSet_filter
  intro x
  rw [memQ_oracle, decide_eq_true_iff, List.mem_toFinset]
  exact ⟨fun h => ⟨sub (List.mem_toFinset.mpr h), h⟩, fun h => h.2⟩

/-! ## The list of pairs -/

/-- The list of pairs of sets as a list of pairs of lists. -/
def encQs (qs : List (Finset V × Finset V)) : List (List V × List V) :=
  qs.map (fun e => (sortSet e.1, sortSet e.2))

/-- Every component in the list of pairs is a nonempty subset of `U`. -/
def ValidQ (U : Finset V) (qs : List (Finset V × Finset V)) : Prop :=
  ∀ e ∈ qs, e.1.Nonempty ∧ e.1 ⊆ U

/-- The number of vertices in the components of the list of pairs. -/
def totQ (qs : List (Finset V × Finset V)) : ℕ := (qs.map (fun e => e.1.card)).sum

theorem parts_card {cs : List (Finset V)} {S : Finset V} (parts : Parts G cs S) :
    (cs.map Finset.card).sum = S.card := by
  induction parts with
  | nil => rfl
  | @cons C D cs dis anti rest ih =>
    rw [List.map_cons, List.sum_cons, ih, Finset.card_union_of_disjoint dis]

theorem totQ_next (S T : Finset V) (rest : List (Finset V × Finset V)) :
    totQ (queueWith (scanPieces G S) T ++ rest) = S.card + totQ rest := by
  unfold totQ queueWith
  rw [List.map_append, List.sum_append, List.map_map]
  congr 1
  exact parts_card G (scanPieces_spec G S).1

theorem validQ_next {U C T : Finset V} {v : V} {rest : List (Finset V × Finset V)}
    (cU : C ⊆ U) (valid : ValidQ U rest) :
    ValidQ U (queueWith (scanPieces G (C.erase v)) T ++ rest) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h
    have piece := (scanPieces_spec G (C.erase v)).2 D hD
    exact ⟨piece.2.1.1, fun x hx => cU (Finset.mem_of_mem_erase (piece.1 hx))⟩
  · exact valid e h

theorem nextQ_oracle (C T : Finset V) (v : V) (rest : List (Finset V × Finset V)) :
    nextQ (oracleOf G) (sortSet C) (sortSet T) v (encQs rest) =
      encQs (queueWith (scanPieces G (C.erase v)) T ++ rest) := by
  unfold nextQ
  rw [filter_erase, sortEach_oracle]
  unfold pairAllL encQs queueWith
  rw [List.map_append, List.map_map, List.map_map] <;> rfl

theorem chooseBlock_meets {U C T' : Finset V} (found : chooseBlock G U C = some T')
    (ne : C.Nonempty) : (C ∩ T').Nonempty := by
  unfold chooseBlock at found
  cases hs : search G (C ∪ rim G U C) (rim G U C) with
  | none =>
    rw [hs] at found
    exact absurd found (by simp)
  | some Z =>
    rw [hs] at found
    have e : retainBlock C Z = T' := Option.some.inj found
    rw [← e]
    unfold retainBlock
    by_cases h : (C ∩ Z).Nonempty
    · rw [if_pos h]
      obtain ⟨x, hx⟩ := h
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx⟩⟩
    · rw [if_neg h, dif_pos ne]
      exact ⟨C.min' ne, Finset.mem_inter.mpr ⟨C.min'_mem ne, Finset.mem_singleton_self _⟩⟩

/-! ## The rounds follow the procedure -/

/-- With a clock at least as long as the number of vertices in the list of pairs, function 306
returns an ordering produced by the procedure, or fails where the procedure fails. -/
theorem orderL_sound (U : Finset V) : ∀ (clock : List V) (qs : List (Finset V × Finset V)),
    ValidQ U qs → totQ qs ≤ clock.length →
    (∀ out, orderL (oracleOf G) clock (sortSet U) (encQs qs) = some out → OrderRun G U qs out) ∧
    (orderL (oracleOf G) clock (sortSet U) (encQs qs) = none →
      ∃ pre s, OrderFails G U qs pre s)
  | clock, [], _, _ => by
    have e : orderL (oracleOf G) clock (sortSet U) (encQs []) = some [] :=
      orderL_nil (oracleOf G) clock (sortSet U)
    constructor
    · intro out h
      rw [e] at h
      have e' : [] = out := Option.some.inj h
      rw [← e']
      exact OrderRun.done
    · intro h
      rw [e] at h
      exact absurd h (by simp)
  | [], (C, T) :: rest, valid, ht => by
    exfalso
    obtain ⟨x, hx⟩ := (valid (C, T) List.mem_cons_self).1
    have pos : 0 < C.card := Finset.card_pos.mpr ⟨x, hx⟩
    have e : totQ ((C, T) :: rest) = C.card + totQ rest := by
      unfold totQ
      rw [List.map_cons, List.sum_cons]
    rw [e] at ht
    simp only [List.length_nil] at ht
    omega
  | k :: cl, (C, T) :: rest, valid, ht => by
    obtain ⟨cne, cU⟩ := valid (C, T) List.mem_cons_self
    have vrest : ValidQ U rest := fun e he => valid e (List.mem_cons_of_mem _ he)
    have etot : totQ ((C, T) :: rest) = C.card + totQ rest := by
      unfold totQ
      rw [List.map_cons, List.sum_cons]
    rw [etot] at ht
    simp only [List.length_cons] at ht
    have enc : encQs ((C, T) :: rest) = (sortSet C, sortSet T) :: encQs rest := rfl
    rw [enc]
    have advance : ∀ (T' : Finset V) (v : V), v ∈ C →
        (∀ out, orderL (oracleOf G) cl (sortSet U)
            (nextQ (oracleOf G) (sortSet C) (sortSet T') v (encQs rest)) = some out →
          OrderRun G U (queueWith (scanPieces G (C.erase v)) T' ++ rest) out) ∧
        (orderL (oracleOf G) cl (sortSet U)
            (nextQ (oracleOf G) (sortSet C) (sortSet T') v (encQs rest)) = none →
          ∃ pre s, OrderFails G U (queueWith (scanPieces G (C.erase v)) T' ++ rest) pre s) := by
      intro T' v vC
      rw [nextQ_oracle]
      apply orderL_sound U cl _ (validQ_next G cU vrest)
      rw [totQ_next, Finset.card_erase_of_mem vC]
      have pos : 0 < C.card := Finset.card_pos.mpr ⟨v, vC⟩
      omega
    by_cases meet : (C ∩ T).Nonempty
    · obtain ⟨w, hw⟩ := sortSet_head (C ∩ T) meet
      have hk : (sortSet C).filter (memQ (oracleOf G) (sortSet T)) = (C ∩ T).min' meet :: w :=
        (filter_inter G C T).trans hw
      have vC : (C ∩ T).min' meet ∈ C := (Finset.mem_inter.mp ((C ∩ T).min'_mem meet)).1
      obtain ⟨ok, bad⟩ := advance T _ vC
      rw [orderL_keep (oracleOf G) k cl (sortSet U) (sortSet C) (sortSet T) (encQs rest) hk]
      constructor
      · intro out h
        cases hr : orderL (oracleOf G) cl (sortSet U)
            (nextQ (oracleOf G) (sortSet C) (sortSet T) ((C ∩ T).min' meet) (encQs rest)) with
        | none =>
          rw [hr] at h
          exact absurd h (by simp)
        | some out' =>
          rw [hr] at h
          have e : (C ∩ T).min' meet :: out' = out := Option.some.inj h
          rw [← e]
          exact OrderRun.keep meet (ok out' hr)
      · intro h
        cases hr : orderL (oracleOf G) cl (sortSet U)
            (nextQ (oracleOf G) (sortSet C) (sortSet T) ((C ∩ T).min' meet) (encQs rest)) with
        | none =>
          obtain ⟨pre, s, f⟩ := bad hr
          exact ⟨_, s, OrderFails.keep meet f⟩
        | some out' =>
          rw [hr] at h
          exact absurd h (by simp)
    · have miss : C ∩ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp meet
      have hk : (sortSet C).filter (memQ (oracleOf G) (sortSet T)) = [] := by
        rw [filter_inter, miss, sortSet_empty]
      have fb := blockL_oracle G U C cU
      cases hc : chooseBlock G U C with
      | none =>
        rw [hc] at fb
        rw [orderL_none (oracleOf G) k cl (sortSet U) (sortSet C) (sortSet T) (encQs rest) hk fb]
        exact ⟨fun out h => absurd h (by simp), fun _ => ⟨[], 1, OrderFails.here miss hc⟩⟩
      | some T' =>
        rw [hc] at fb
        have meet' := chooseBlock_meets G hc cne
        obtain ⟨w, hw⟩ := sortSet_head (C ∩ T') meet'
        have hk' : (sortSet C).filter (memQ (oracleOf G) (sortSet T')) =
            (C ∩ T').min' meet' :: w := (filter_inter G C T').trans hw
        have vC : (C ∩ T').min' meet' ∈ C :=
          (Finset.mem_inter.mp ((C ∩ T').min'_mem meet')).1
        obtain ⟨ok, bad⟩ := advance T' _ vC
        rw [orderL_fresh (oracleOf G) k cl (sortSet U) (sortSet C) (sortSet T) (encQs rest)
          hk fb hk']
        constructor
        · intro out h
          cases hr : orderL (oracleOf G) cl (sortSet U)
              (nextQ (oracleOf G) (sortSet C) (sortSet T') ((C ∩ T').min' meet')
                (encQs rest)) with
          | none =>
            rw [hr] at h
            exact absurd h (by simp)
          | some out' =>
            rw [hr] at h
            have e : (C ∩ T').min' meet' :: out' = out := Option.some.inj h
            rw [← e]
            exact OrderRun.fresh miss hc meet' (ok out' hr)
        · intro h
          cases hr : orderL (oracleOf G) cl (sortSet U)
              (nextQ (oracleOf G) (sortSet C) (sortSet T') ((C ∩ T').min' meet')
                (encQs rest)) with
          | none =>
            obtain ⟨pre, s, f⟩ := bad hr
            exact ⟨_, s + 1, OrderFails.fresh miss hc meet' f⟩
          | some out' =>
            rw [hr] at h
            exact absurd h (by simp)

/-! ## Failing runs -/

/-- A failing run excludes a successful run from the same list of pairs. -/
theorem orderFails_not_run {U : Finset V} {q : List (Finset V × Finset V)} {pre : List V}
    {s : ℕ} (fails : OrderFails G U q pre s) : ∀ out, ¬ OrderRun G U q out := by
  induction fails with
  | here miss fail =>
    intro out run
    cases run with
    | keep meet _ =>
      rw [miss] at meet
      exact Finset.not_nonempty_empty meet
    | fresh _ found _ _ =>
      rw [fail] at found
      exact absurd found (by simp)
  | keep meet later ih =>
    intro out run
    cases run with
    | keep meet2 run2 => exact ih _ run2
    | fresh miss _ _ _ =>
      rw [miss] at meet
      exact Finset.not_nonempty_empty meet
  | fresh miss found meet later ih =>
    intro out run
    cases run with
    | keep meet2 _ =>
      rw [miss] at meet2
      exact Finset.not_nonempty_empty meet2
    | fresh _ found2 meet2 run2 =>
      have e := Option.some.inj (found.symm.trans found2)
      subst e
      exact ih _ run2

/-- A failing run makes at most one search before each appended vertex and one more at the
end; with nonempty components in the list of pairs this is at most the number of their
vertices (paper.tex 1766). -/
theorem orderFails_count {U : Finset V} {q : List (Finset V × Finset V)} {pre : List V}
    {s : ℕ} (fails : OrderFails G U q pre s) :
    ValidQ U q → s ≤ pre.length + 1 ∧ pre.length + 1 ≤ totQ q := by
  induction fails with
  | @here C T rest miss fail =>
    intro valid
    obtain ⟨x, hx⟩ := (valid (C, T) List.mem_cons_self).1
    have pos : 0 < C.card := Finset.card_pos.mpr ⟨x, hx⟩
    have e : totQ ((C, T) :: rest) = C.card + totQ rest := by
      unfold totQ
      rw [List.map_cons, List.sum_cons]
    rw [e]
    simp only [List.length_nil]
    omega
  | @keep C T rest pre s meet later ih =>
    intro valid
    obtain ⟨_, cU⟩ := valid (C, T) List.mem_cons_self
    have vC : (C ∩ T).min' meet ∈ C := (Finset.mem_inter.mp ((C ∩ T).min'_mem meet)).1
    have pos : 0 < C.card := Finset.card_pos.mpr ⟨_, vC⟩
    obtain ⟨i1, i2⟩ := ih (validQ_next G cU (fun e he => valid e (List.mem_cons_of_mem _ he)))
    rw [totQ_next, Finset.card_erase_of_mem vC] at i2
    have e : totQ ((C, T) :: rest) = C.card + totQ rest := by
      unfold totQ
      rw [List.map_cons, List.sum_cons]
    rw [e]
    simp only [List.length_cons]
    omega
  | @fresh C T T' rest pre s miss found meet later ih =>
    intro valid
    obtain ⟨_, cU⟩ := valid (C, T) List.mem_cons_self
    have vC : (C ∩ T').min' meet ∈ C := (Finset.mem_inter.mp ((C ∩ T').min'_mem meet)).1
    have pos : 0 < C.card := Finset.card_pos.mpr ⟨_, vC⟩
    obtain ⟨i1, i2⟩ := ih (validQ_next G cU (fun e he => valid e (List.mem_cons_of_mem _ he)))
    rw [totQ_next, Finset.card_erase_of_mem vC] at i2
    have e : totQ ((C, T) :: rest) = C.card + totQ rest := by
      unfold totQ
      rw [List.map_cons, List.sum_cons]
    rw [e]
    simp only [List.length_cons]
    omega

/-! ## Function 307 -/

/-- The initial list of pairs: the components of `H = G[U]`, each with the empty set. -/
theorem procL_oracle (U : Finset V) :
    procL (oracleOf G) (sortSet U) =
      orderL (oracleOf G) (sortSet U) (sortSet U) (encQs (queueWith (scanPieces G U) ∅)) := by
  unfold procL
  rw [sortEach_oracle]
  congr 1
  unfold pairAllL encQs queueWith
  rw [List.append_nil, List.map_map, List.map_map]
  apply List.map_congr_left
  intro C _
  show (sortSet C, ([] : List V)) = (sortSet C, sortSet ∅)
  rw [sortSet_empty]

/-- paper.tex 974-986 and 1766-1828: function 307 on the list of `U` takes at most `procB |U|`
steps. It returns an ordering that the procedure of Sec. 3.2 produces (`ProcedureOrder`), or
it reports failure, and then the procedure has a failing run, which makes at most `|U|`
searches, the failed one included. -/
theorem proc_run (n : ℕ) (U : Finset V) : ∃ (c : ℕ) (res : Option (List V)),
    Eval n (oracleOf G) prog (argsEnv [encL (sortSet U)]) procBody (encO res) c ∧
    c ≤ procB U.card ∧
    (∀ ord, res = some ord → ProcedureOrder G U ord) ∧
    (res = none → ∃ pre s, OrderFails G U (queueWith (scanPieces G U) ∅) pre s ∧ s ≤ U.card) := by
  obtain ⟨c, h, b⟩ := proc_spec n (oracleOf G) (sortSet U)
  have hlen : (sortSet U).length = U.card := Finset.length_sort (· ≤ ·)
  rw [hlen] at b
  have valid : ValidQ U (queueWith (scanPieces G U) ∅) := by
    intro e he
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp he
    have piece := (scanPieces_spec G U).2 D hD
    exact ⟨piece.2.1.1, piece.1⟩
  have tot : totQ (queueWith (scanPieces G U) ∅) = U.card := by
    have j := totQ_next G U ∅ []
    rw [List.append_nil] at j
    rw [j]
    show U.card + 0 = U.card
    omega
  obtain ⟨ok, bad⟩ := orderL_sound G U (sortSet U) (queueWith (scanPieces G U) ∅) valid
    (by rw [tot, hlen])
  rw [← procL_oracle] at ok bad
  refine ⟨c, procL (oracleOf G) (sortSet U), h, b, ok, ?_⟩
  intro hnone
  obtain ⟨pre, s, f⟩ := bad hnone
  obtain ⟨i1, i2⟩ := orderFails_count G f valid
  rw [tot] at i2
  exact ⟨pre, s, f, by omega⟩

end Graph

end Lang

end EHFPaper
