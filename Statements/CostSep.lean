import Statements.CostEnum

/-!
# Operation count of sec:time: the search of function 35 is the search of the paper

`sepL_eq`: on the vertex set `J` listed in the fixed order, the list function `sepL` computed
by function 35 equals `EHFPaper.search G J B` (paper.tex 955-958): the candidates are the
unions of exactly `min(K, |C(J)|)` distinct members of the family, a candidate passes exactly
when it satisfies Eq. (3) with the constant K, and the result is the passing candidate whose
increasing list is lexicographically least, or nothing when no candidate passes.
`sep_set_spec` combines this with the step bound of `CostEnum`. Both hold on every graph.
-/

namespace EHFPaper.Lang

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## The enumeration as a fold over complete choices -/

/-- The complete choices of the enumeration, in the order in which they are met. -/
def selsL {ι : Type} : List Unit → List (List ι) → List (List ι) → List (List (List ι))
  | [], _, ch => [ch]
  | _ :: _, [], _ => []
  | k :: cl, C :: Ft, ch => selsL cl Ft (C :: ch) ++ selsL (k :: cl) Ft ch

theorem selsL_nil {ι : Type} (F ch : List (List ι)) : selsL [] F ch = [ch] := by
  cases F <;> rfl

theorem enumL_fold {ι : Type} (ev : List (List ι) → Option (List ι) → Option (List ι)) :
    ∀ (cl : List Unit) (F ch : List (List ι)) (best : Option (List ι)),
      enumL ev cl F ch best = (selsL cl F ch).foldl (fun b s => ev s b) best
  | [], F, ch, best => by
    rw [enumL_nil, selsL_nil] <;> rfl
  | _ :: _, [], _, _ => rfl
  | k :: cl, C :: Ft, ch, best => by
    show enumL ev (k :: cl) Ft ch (enumL ev cl Ft (C :: ch) best) =
      (selsL cl Ft (C :: ch) ++ selsL (k :: cl) Ft ch).foldl (fun b s => ev s b) best
    rw [List.foldl_append, enumL_fold ev cl Ft (C :: ch) best, enumL_fold ev (k :: cl) Ft ch]

/-- The complete choices are the sublists of the family with the required number of members,
in reverse order in front of the members chosen before. -/
theorem mem_selsL {ι : Type} : ∀ (cl : List Unit) (F ch : List (List ι)) (s : List (List ι)),
    s ∈ selsL cl F ch ↔ ∃ T : List (List ι), T.Sublist F ∧ T.length = cl.length ∧
      s = T.reverse ++ ch
  | [], F, ch, s => by
    rw [selsL_nil, List.mem_singleton]
    constructor
    · intro h
      exact ⟨[], List.nil_sublist _, rfl, by rw [h] <;> rfl⟩
    · rintro ⟨T, _, hl, hs⟩
      have e : T = [] := List.eq_nil_of_length_eq_zero hl
      rw [hs, e] <;> rfl
  | k :: cl, [], ch, s => by
    constructor
    · intro h
      exact absurd h (by simp [selsL])
    · rintro ⟨T, hT, hl, _⟩
      have e : T = [] := List.eq_nil_of_sublist_nil hT
      rw [e] at hl
      simp at hl
  | k :: cl, C :: Ft, ch, s => by
    show s ∈ selsL cl Ft (C :: ch) ++ selsL (k :: cl) Ft ch ↔ _
    rw [List.mem_append, mem_selsL cl Ft (C :: ch) s, mem_selsL (k :: cl) Ft ch s]
    constructor
    · rintro (⟨T, hT, hl, hs⟩ | ⟨T, hT, hl, hs⟩)
      · refine ⟨C :: T, hT.cons₂ C, by simp [hl], ?_⟩
        rw [hs]
        simp
      · exact ⟨T, hT.cons C, hl, hs⟩
    · rintro ⟨T, hT, hl, hs⟩
      rcases List.sublist_cons_iff.mp hT with h1 | ⟨r, hr, hrs⟩
      · exact Or.inr ⟨T, h1, hl, hs⟩
      · left
        rw [hr] at hl hs
        refine ⟨r, hrs, by simpa using hl, ?_⟩
        rw [hs]
        simp

/-! ## The least passing candidate of a fold -/

/-- Keep the least passing element: `ltb zb z` says that `z` is less than `zb`. -/
def stepMin {α : Type} (p : α → Bool) (ltb : α → α → Bool) (b : Option α) (z : α) : Option α :=
  bif p z then
    match b with
    | none => some z
    | some zb => bif ltb zb z then some z else some zb
  else b

/-- The fold of `stepMin` returns nothing exactly when nothing passes, and otherwise a passing
element that no passing element is less than. -/
theorem foldMin {α : Type} (p : α → Bool) (ltb : α → α → Bool) (R : α → α → Prop)
    (hR : ∀ zb z, ltb zb z = true ↔ R z zb) (irr : ∀ a, ¬ R a a)
    (tr : ∀ a b c, R a b → R b c → R a c) (tri : ∀ a b, R a b ∨ a = b ∨ R b a) :
    ∀ (zs : List α) (best : Option α),
      (zs.foldl (stepMin p ltb) best = none ↔ best = none ∧ ∀ z, z ∈ zs → p z = false) ∧
      ∀ m, zs.foldl (stepMin p ltb) best = some m →
        (best = some m ∨ (m ∈ zs ∧ p m = true)) ∧
        (∀ z, z ∈ zs → p z = true → ¬ R z m) ∧ (∀ zb, best = some zb → ¬ R zb m)
  | [], best => by
    refine ⟨⟨fun h => ⟨h, fun z hz => absurd hz (by simp)⟩, fun h => h.1⟩, fun m hm => ?_⟩
    have hm' : best = some m := hm
    refine ⟨Or.inl hm', fun z hz => absurd hz (by simp), fun zb hzb => ?_⟩
    have e : zb = m := Option.some.inj (hzb.symm.trans hm')
    rw [e]
    exact irr m
  | z :: t, best => by
    obtain ⟨ihA, ihB⟩ := foldMin p ltb R hR irr tr tri t (stepMin p ltb best z)
    rw [List.foldl_cons]
    cases hp : p z with
    | false =>
      have e : stepMin p ltb best z = best := by
        unfold stepMin
        rw [hp] <;> rfl
      rw [e] at ihA ihB
      refine ⟨?_, fun m hm => ?_⟩
      · rw [e, ihA]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with h3 | h3
          · rw [h3]
            exact hp
          · exact h2 y h3
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩
      · rw [e] at hm
        obtain ⟨b1, b2, b3⟩ := ihB m hm
        refine ⟨?_, fun y hy py => ?_, b3⟩
        · rcases b1 with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rcases List.mem_cons.mp hy with h3 | h3
          · rw [h3, hp] at py
            exact absurd py (by simp)
          · exact b2 y h3 py
    | true =>
      cases best with
      | none =>
        have e : stepMin p ltb none z = some z := by
          unfold stepMin
          rw [hp] <;> rfl
        rw [e] at ihA ihB
        refine ⟨?_, fun m hm => ?_⟩
        · rw [e]
          constructor
          · intro h
            exact absurd (ihA.mp h).1 (by simp)
          · rintro ⟨_, h2⟩
            have j := h2 z List.mem_cons_self
            rw [hp] at j
            exact absurd j (by simp)
        · rw [e] at hm
          obtain ⟨b1, b2, b3⟩ := ihB m hm
          refine ⟨Or.inr ?_, fun y hy py => ?_, fun zb hzb => absurd hzb (by simp)⟩
          · rcases b1 with h1 | ⟨h1, h2⟩
            · have e2 : z = m := Option.some.inj h1
              rw [← e2]
              exact ⟨List.mem_cons_self, hp⟩
            · exact ⟨List.mem_cons_of_mem _ h1, h2⟩
          · rcases List.mem_cons.mp hy with h3 | h3
            · rw [h3]
              exact b3 z rfl
            · exact b2 y h3 py
      | some zb =>
        cases hl : ltb zb z with
        | true =>
          have hRz : R z zb := (hR zb z).mp hl
          have e : stepMin p ltb (some zb) z = some z := by
            unfold stepMin
            rw [hp]
            show (bif ltb zb z then some z else some zb) = some z
            rw [hl] <;> rfl
          rw [e] at ihA ihB
          refine ⟨?_, fun m hm => ?_⟩
          · rw [e]
            constructor
            · intro h
              exact absurd (ihA.mp h).1 (by simp)
            · rintro ⟨h1, _⟩
              exact absurd h1 (by simp)
          · rw [e] at hm
            obtain ⟨b1, b2, b3⟩ := ihB m hm
            refine ⟨Or.inr ?_, fun y hy py => ?_, fun zb' hzb' => ?_⟩
            · rcases b1 with h1 | ⟨h1, h2⟩
              · have e2 : z = m := Option.some.inj h1
                rw [← e2]
                exact ⟨List.mem_cons_self, hp⟩
              · exact ⟨List.mem_cons_of_mem _ h1, h2⟩
            · rcases List.mem_cons.mp hy with h3 | h3
              · rw [h3]
                exact b3 z rfl
              · exact b2 y h3 py
            · have e3 : zb = zb' := Option.some.inj hzb'
              rw [← e3]
              intro k
              exact b3 z rfl (tr z zb m hRz k)
        | false =>
          have hnR : ¬ R z zb := fun k => by
            have j := (hR zb z).mpr k
            rw [hl] at j
            exact absurd j (by simp)
          have e : stepMin p ltb (some zb) z = some zb := by
            unfold stepMin
            rw [hp]
            show (bif ltb zb z then some z else some zb) = some zb
            rw [hl] <;> rfl
          rw [e] at ihA ihB
          refine ⟨?_, fun m hm => ?_⟩
          · rw [e]
            constructor
            · intro h
              exact absurd (ihA.mp h).1 (by simp)
            · rintro ⟨h1, _⟩
              exact absurd h1 (by simp)
          · rw [e] at hm
            obtain ⟨b1, b2, b3⟩ := ihB m hm
            have hzbm : ¬ R zb m := b3 zb rfl
            refine ⟨?_, fun y hy py => ?_, b3⟩
            · rcases b1 with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
            · rcases List.mem_cons.mp hy with h3 | h3
              · rw [h3]
                intro k
                rcases tri zb m with t1 | t1 | t1
                · exact hzbm t1
                · rw [t1] at hnR
                  exact hnR k
                · exact hnR (tr z m zb k t1)
              · exact b2 y h3 py

theorem evQ_step {ι : Type} (o : Oracle ι) (J B : List ι) (kcl1 : List Unit)
    (ch : List (List ι)) (best : Option (List ι)) :
    evQ o J B kcl1 ch best =
      stepMin (fun Z => passQ o J B Z kcl1) (lexR o) best (J.filter (unionQ o ch)) := by
  cases best <;> rfl

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## The order on lists -/

/-- Lexicographic order on lists of vertices, a proper prefix first (paper.tex 957). -/
abbrev LexLt (x y : List V) : Prop := List.Lex (· < ·) x y

theorem lex_cons_inv {a y : V} {s t : List V} (h : LexLt (a :: s) (y :: t)) :
    a < y ∨ (a = y ∧ LexLt s t) := by
  cases h with
  | rel h' => exact Or.inl h'
  | cons h' => exact Or.inr ⟨rfl, h'⟩

theorem lexR_oracle : ∀ (ys xs : List V), lexR (oracleOf G) ys xs = true ↔ LexLt xs ys
  | [], xs => by
    constructor
    · intro h
      exact absurd h (by simp [lexR])
    · intro h
      cases h
  | y :: t, [] => by
    constructor
    · intro _
      exact List.Lex.nil
    · intro _
      rfl
  | y :: t, a :: s => by
    have e : lexR (oracleOf G) (y :: t) (a :: s) =
        (isLt ((oracleOf G).cmp a y) || (!isLt ((oracleOf G).cmp y a) && lexR (oracleOf G) t s)) :=
      rfl
    have ih := lexR_oracle t s
    rw [e, oracleOf_isLt, oracleOf_isLt]
    constructor
    · intro h
      by_cases h1 : a < y
      · exact List.Lex.rel h1
      · by_cases h2 : y < a
        · simp [h1, h2] at h
        · have eq : a = y := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          have h3 : lexR (oracleOf G) t s = true := by simpa [h1, h2] using h
          rw [eq]
          exact List.Lex.cons (ih.mp h3)
    · intro h
      rcases lex_cons_inv h with h' | ⟨eq, h'⟩
      · simp [h']
      · have n1 : ¬ a < y := by rw [eq]; exact lt_irrefl y
        have n2 : ¬ y < a := by rw [eq]; exact lt_irrefl y
        simp [n1, n2, ih.mpr h']

theorem lexLt_irr (a : List V) : ¬ LexLt a a := fun h => lt_irrefl a h

theorem lexLt_trans (a b c : List V) (h1 : LexLt a b) (h2 : LexLt b c) : LexLt a c :=
  lt_trans (a := a) (b := b) (c := c) h1 h2

theorem lexLt_tri (a b : List V) : LexLt a b ∨ a = b ∨ LexLt b a := lt_trichotomy a b

/-! ## The candidates -/

theorem unionQ_oracle (v : V) : ∀ (Cs : List (List V)),
    unionQ (oracleOf G) Cs v = true ↔ ∃ C, C ∈ Cs ∧ v ∈ C
  | [] => by
    constructor
    · intro h
      exact absurd h (by simp [unionQ, anyMemQ])
    · rintro ⟨C, hC, _⟩
      exact absurd hC (by simp)
  | C :: t => by
    have e : unionQ (oracleOf G) (C :: t) v =
        (memQ (oracleOf G) C v || unionQ (oracleOf G) t v) := rfl
    rw [e, Bool.or_eq_true, unionQ_oracle v t, memQ_oracle, decide_eq_true_iff]
    constructor
    · rintro (h | ⟨D, hD, hv⟩)
      · exact ⟨C, List.mem_cons_self, h⟩
      · exact ⟨D, List.mem_cons_of_mem _ hD, hv⟩
    · rintro ⟨D, hD, hv⟩
      rcases List.mem_cons.mp hD with e2 | e2
      · left
        rw [← e2]
        exact hv
      · right
        exact ⟨D, e2, hv⟩

/-- The facts about the family that the search uses. -/
structure FamFacts (J : Finset V) (F : List (List V)) : Prop where
  nodup : F.Nodup
  sub : ∀ l, l ∈ F → l.Sublist (sortSet J)
  mem : ∀ X : Finset V, X ∈ cliqueFamily G J ↔ ∃ l, l ∈ F ∧ l.toFinset = X

theorem famFacts (J : Finset V) : FamFacts G J (famL (oracleOf G) (sortSet J)) := by
  obtain ⟨h1, h2, h3⟩ := fam_family G J
  exact ⟨h1, h2, h3⟩

theorem FamFacts.inj {J : Finset V} {F : List (List V)} (ff : FamFacts G J F) :
    ∀ l1, l1 ∈ F → ∀ l2, l2 ∈ F → l1.toFinset = l2.toFinset → l1 = l2 := by
  intro l1 h1 l2 h2 e
  calc l1 = sortSet l1.toFinset := sortSet_of_sublist (ff.sub l1 h1)
    _ = sortSet l2.toFinset := by rw [e]
    _ = l2 := (sortSet_of_sublist (ff.sub l2 h2)).symm

/-- The family has as many members as the list has entries. -/
theorem FamFacts.card {J : Finset V} {F : List (List V)} (ff : FamFacts G J F) :
    (cliqueFamily G J).card = F.length := by
  have ndm : (F.map List.toFinset).Nodup := List.Nodup.map_on (FamFacts.inj G ff) ff.nodup
  have eCF : cliqueFamily G J = (F.map List.toFinset).toFinset := by
    ext X
    rw [ff.mem X, List.mem_toFinset, List.mem_map]
  rw [eCF, List.toFinset_card_of_nodup ndm, List.length_map]

/-- A sublist `T` of the family is a subfamily with `|T|` members, and the union computed for
it is the union of that subfamily in the fixed order. -/
theorem FamFacts.choice {J : Finset V} {F : List (List V)} (ff : FamFacts G J F)
    (T : List (List V)) (hT : T.Sublist F) :
    (T.map List.toFinset).toFinset ⊆ cliqueFamily G J ∧
    ((T.map List.toFinset).toFinset).card = T.length ∧
    (sortSet J).filter (unionQ (oracleOf G) (T.reverse ++ [])) =
      sortSet (((T.map List.toFinset).toFinset).biUnion id) := by
  have ndT : T.Nodup := ff.nodup.sublist hT
  have ndm : (T.map List.toFinset).Nodup :=
    List.Nodup.map_on (fun l1 h1 l2 h2 e =>
      FamFacts.inj G ff l1 (hT.subset h1) l2 (hT.subset h2) e) ndT
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨l, hl, e⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
    exact (ff.mem X).mpr ⟨l, hT.subset hl, e⟩
  · rw [List.toFinset_card_of_nodup ndm, List.length_map]
  · have key := sortSet_of_sublist (S := J)
      (List.filter_sublist (l := sortSet J) (p := unionQ (oracleOf G) (T.reverse ++ [])))
    have ef : ((sortSet J).filter (unionQ (oracleOf G) (T.reverse ++ []))).toFinset =
        ((T.map List.toFinset).toFinset).biUnion id := by
      ext v
      rw [List.mem_toFinset, List.mem_filter, unionQ_oracle, Finset.mem_biUnion]
      constructor
      · rintro ⟨_, C, hC, hv⟩
        have hC' : C ∈ T := by simpa using hC
        exact ⟨C.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨C, hC', rfl⟩),
          List.mem_toFinset.mpr hv⟩
      · rintro ⟨X, hX, hv⟩
        obtain ⟨l, hl, e⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
        have hv' : v ∈ l := by
          rw [← e] at hv
          exact List.mem_toFinset.mp hv
        exact ⟨(ff.sub l (hT.subset hl)).subset hv', l, by simpa using hl, hv'⟩
    rw [ef] at key
    exact key

/-- The unions computed for the complete choices are exactly the candidates of the paper,
listed in the fixed order. -/
theorem FamFacts.cands {J : Finset V} {F : List (List V)} (ff : FamFacts G J F)
    (cl : List Unit) (hcl : cl.length = min paperK (cliqueFamily G J).card) (z : List V) :
    (∃ s, s ∈ selsL cl F [] ∧ (sortSet J).filter (unionQ (oracleOf G) s) = z) ↔
      ∃ Zs, Zs ∈ searchCandidates G J ∧ sortSet Zs = z := by
  constructor
  · rintro ⟨s, hs, hz⟩
    obtain ⟨T, hT, hl, e⟩ := (mem_selsL cl F [] s).mp hs
    obtain ⟨c1, c2, c3⟩ := FamFacts.choice G ff T hT
    refine ⟨((T.map List.toFinset).toFinset).biUnion id, ?_, ?_⟩
    · unfold searchCandidates
      exact Finset.mem_image.mpr ⟨(T.map List.toFinset).toFinset,
        Finset.mem_powersetCard.mpr ⟨c1, by rw [c2, hl, hcl]⟩, rfl⟩
    · rw [← hz, e, c3]
  · rintro ⟨Zs, hZ, hz⟩
    unfold searchCandidates at hZ
    obtain ⟨T', hT', eZ⟩ := Finset.mem_image.mp hZ
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT'
    have hTs : (F.filter (fun l => decide (l.toFinset ∈ T'))).Sublist F := List.filter_sublist
    obtain ⟨c1, c2, c3⟩ := FamFacts.choice G ff _ hTs
    have eT : ((F.filter (fun l => decide (l.toFinset ∈ T'))).map List.toFinset).toFinset = T' := by
      ext X
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨l, hl, e⟩
        have j := (List.mem_filter.mp hl).2
        rw [decide_eq_true_iff] at j
        rw [← e]
        exact j
      · intro hX
        obtain ⟨l, hl, e⟩ := (ff.mem X).mp (hsub hX)
        exact ⟨l, List.mem_filter.mpr ⟨hl, by rw [decide_eq_true_iff, e]; exact hX⟩, e⟩
    rw [eT] at c2 c3
    refine ⟨(F.filter (fun l => decide (l.toFinset ∈ T'))).reverse ++ [],
      (mem_selsL cl F [] _).mpr ⟨_, hTs, by rw [← c2, hcard, hcl], rfl⟩, ?_⟩
    rw [c3, ← hz, ← eZ] <;> rfl

theorem cand_sub {J : Finset V} {F : List (List V)} (ff : FamFacts G J F) (Zs : Finset V)
    (hZ : Zs ∈ searchCandidates G J) : Zs ⊆ J := by
  unfold searchCandidates at hZ
  obtain ⟨T', hT', eZ⟩ := Finset.mem_image.mp hZ
  obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hT'
  intro v hv
  rw [← eZ] at hv
  obtain ⟨X, hX, hvX⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨l, hl, e⟩ := (ff.mem X).mp (hsub hX)
  have hvl : v ∈ l := by
    have hvX' : v ∈ X := hvX
    rw [← e] at hvX'
    exact List.mem_toFinset.mp hvX'
  exact (Finset.mem_sort (· ≤ ·)).mp ((ff.sub l hl).subset hvl)

/-- Eq. (3) for a candidate listed in the fixed order is the test of function 28. -/
theorem pass_iff (J : Finset V) (Bl : List V) (Zs : Finset V) (hZ : Zs ⊆ J) :
    passQ (oracleOf G) (sortSet J) Bl (sortSet Zs) (List.replicate (10074 + 1) ()) = true ↔
      IsBalancedSeparator G J Bl.toFinset Zs := by
  have h := passQ_iff G (sortSet J) Bl (sortSet Zs) (Finset.sort_nodup J (· ≤ ·)) 10074
  have eJ : (sortSet J).toFinset = J := Finset.sort_toFinset J (· ≤ ·)
  have eZ : (sortSet Zs).toFinset = Zs := Finset.sort_toFinset Zs (· ≤ ·)
  rw [eJ, eZ] at h
  rw [h]
  unfold IsBalancedSeparator BalancedFor
  constructor
  · intro k
    exact ⟨hZ, k⟩
  · intro k
    exact k.2

/-- The passing candidates of the paper are the passing unions of the complete choices. -/
theorem passing_iff {J : Finset V} {F : List (List V)} (ff : FamFacts G J F) (Bl : List V)
    (cl : List Unit) (hcl : cl.length = min paperK (cliqueFamily G J).card) (z : List V) :
    z ∈ searchPassing G J Bl.toFinset ↔
      z ∈ (selsL cl F []).map (fun s => (sortSet J).filter (unionQ (oracleOf G) s)) ∧
        passQ (oracleOf G) (sortSet J) Bl z (List.replicate (10074 + 1) ()) = true := by
  have hc := FamFacts.cands G ff cl hcl z
  simp only [searchPassing, Finset.mem_image, Finset.mem_filter]
  rw [List.mem_map]
  constructor
  · rintro ⟨Zs, ⟨hZ, hbal⟩, hz⟩
    refine ⟨hc.mpr ⟨Zs, hZ, hz⟩, ?_⟩
    rw [← hz]
    exact (pass_iff G J Bl Zs (cand_sub G ff Zs hZ)).mpr hbal
  · rintro ⟨hs, hp⟩
    obtain ⟨Zs, hZ, hz⟩ := hc.mp hs
    refine ⟨Zs, ⟨hZ, ?_⟩, hz⟩
    rw [← hz] at hp
    exact (pass_iff G J Bl Zs (cand_sub G ff Zs hZ)).mp hp

/-- paper.tex 955-958: on the vertex set `J` listed in the fixed order, the list function of
function 35 is the search of the paper: the passing candidate with the lexicographically
least increasing list, or nothing when the search fails. No hypothesis on the graph. -/
theorem sepL_eq (J : Finset V) (Bl : List V) :
    sepL (oracleOf G) (sortSet J) Bl = (search G J Bl.toFinset).map sortSet := by
  have ff := famFacts G J
  have hcard := FamFacts.card G ff
  obtain ⟨_, _, m3, m4⟩ := minU_len (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J))
  rw [List.length_replicate] at m3 m4
  have hcl : (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J))).length =
      min paperK (cliqueFamily G J).card := by
    rw [hcard]
    show _ = min 10074 (famL (oracleOf G) (sortSet J)).length
    by_cases hle : 10074 ≤ (famL (oracleOf G) (sortSet J)).length
    · rw [m3 hle, Nat.min_eq_left hle]
    · have hle' : (famL (oracleOf G) (sortSet J)).length ≤ 10074 := by omega
      rw [m4 hle', Nat.min_eq_right hle']
  have hpass := passing_iff G ff Bl _ hcl
  have efold : sepL (oracleOf G) (sortSet J) Bl =
      ((selsL (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J)))
        (famL (oracleOf G) (sortSet J)) []).map
          (fun s => (sortSet J).filter (unionQ (oracleOf G) s))).foldl
        (stepMin (fun Z => passQ (oracleOf G) (sortSet J) Bl Z (List.replicate (10074 + 1) ()))
          (lexR (oracleOf G))) none := by
    unfold sepL
    rw [enumL_fold, List.foldl_map]
    congr 1
    funext b s
    exact evQ_step (oracleOf G) (sortSet J) Bl _ s b
  obtain ⟨fA, fB⟩ := foldMin
    (fun Z => passQ (oracleOf G) (sortSet J) Bl Z (List.replicate (10074 + 1) ()))
    (lexR (oracleOf G)) (fun x y : List V => LexLt x y) (fun zb z => lexR_oracle G zb z)
    lexLt_irr lexLt_trans lexLt_tri
    ((selsL (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J)))
      (famL (oracleOf G) (sortSet J)) []).map
        (fun s => (sortSet J).filter (unionQ (oracleOf G) s))) none
  rw [efold]
  cases hres : ((selsL (minU (List.replicate 10074 ()) (famL (oracleOf G) (sortSet J)))
      (famL (oracleOf G) (sortSet J)) []).map
        (fun s => (sortSet J).filter (unionQ (oracleOf G) s))).foldl
      (stepMin (fun Z => passQ (oracleOf G) (sortSet J) Bl Z (List.replicate (10074 + 1) ()))
        (lexR (oracleOf G))) none with
  | none =>
    have hnone := (fA.mp hres).2
    have hne : ¬ (searchPassing G J Bl.toFinset).Nonempty := by
      rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := (hpass z).mp hz
      have j := hnone z h1
      rw [h2] at j
      exact absurd j (by simp)
    unfold search
    rw [dif_neg hne] <;> rfl
  | some m =>
    obtain ⟨b1, b2, _⟩ := fB m hres
    have hm : m ∈ searchPassing G J Bl.toFinset := by
      rcases b1 with h1 | ⟨h1, h2⟩
      · exact absurd h1 (by simp)
      · exact (hpass m).mpr ⟨h1, h2⟩
    have hmin : ∀ z, z ∈ searchPassing G J Bl.toFinset → ¬ LexLt z m := by
      intro z hz
      obtain ⟨h1, h2⟩ := (hpass z).mp hz
      exact b2 z h1 h2
    have hne : (searchPassing G J Bl.toFinset).Nonempty := ⟨m, hm⟩
    have hle : (searchPassing G J Bl.toFinset).min' hne ≤ m := Finset.min'_le _ m hm
    have hmu : (searchPassing G J Bl.toFinset).min' hne = m := by
      rcases lt_or_eq_of_le hle with h | h
      · exact absurd h (hmin _ (Finset.min'_mem _ hne))
      · exact h
    have hsorted : sortSet m.toFinset = m := by
      have hm' := hm
      simp only [searchPassing, Finset.mem_image, Finset.mem_filter] at hm'
      obtain ⟨Zs, _, hz⟩ := hm'
      rw [← hz]
      show sortSet (sortSet Zs).toFinset = sortSet Zs
      rw [show (sortSet Zs).toFinset = Zs from Finset.sort_toFinset Zs (· ≤ ·)]
    unfold search
    rw [dif_pos hne, hmu]
    show some m = some (sortSet m.toFinset)
    rw [hsorted]

/-- paper.tex 955-958 and 1797-1820: on the vertex set `J` listed in the fixed order and a list
`Bl`, function 35 returns the result of the search of the paper for `J` and the set of `Bl`
(nothing when the search fails, the chosen union in the fixed order otherwise) in at most
`sepB |J| |Bl|` steps. No hypothesis on the graph. -/
theorem sep_set_spec (n : ℕ) (J : Finset V) (Bl : List V) : ∃ c,
    Eval n (oracleOf G) prog (argsEnv [encL (sortSet J), encL Bl]) sepSearchBody
      (encO ((search G J Bl.toFinset).map sortSet)) c ∧ c ≤ sepB J.card Bl.length := by
  obtain ⟨c, h, b⟩ := sep_spec n (oracleOf G) (sortSet J) Bl
  have hlen : (sortSet J).length = J.card := Finset.length_sort (· ≤ ·)
  rw [hlen] at b
  rw [sepL_eq] at h
  exact ⟨c, h, b⟩

end Graph

end EHFPaper.Lang
