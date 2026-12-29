import Statements.CostUnion

/-!
# Operation count of sec:time: choosing x and r (paper.tex 1735-1755)

Functions 7-10 of the program. `pick_spec`: on the current vertex set `S` listed in the fixed
order, function 10 returns the encoding of `pickPure G S` in at most `81 (|S|+1)^4` steps, on
every graph. `pickPure_some`: a pair returned by `pickPure G S` is the pair of
`EHFPaper.IsChosenPair`; `pickPure_none`: when `pickPure G S` is `none`, the graph induced by
`S` has no edge.
-/

namespace EHFPaper.Lang

open EHFExchange EHFMinimumEdge

/-! ## Function 7 on an arbitrary oracle -/

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 7 compares the lengths of two lists, in at most `4 |ys| + 3` steps. -/
theorem shorter_spec : ∀ (xs ys : List ι), ∃ c,
    Eval n o prog (argsEnv [encL xs, encL ys]) shorterBody
      (Val.bool (decide (xs.length < ys.length))) c ∧ c ≤ 4 * ys.length + 3
  | xs, [] => by
    have e : decide (xs.length < ([] : List ι).length) = false := by simp
    rw [e]
    exact ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)), by simp⟩
  | [], y :: t => by
    have e : decide (([] : List ι).length < (y :: t).length) = true := by simp
    rw [e]
    refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
      (Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl))), ?_⟩
    simp only [List.length_cons]
    omega
  | a :: s, y :: t => by
    obtain ⟨c1, h1, b1⟩ := shorter_spec s t
    have e : decide ((a :: s).length < (y :: t).length) = decide (s.length < t.length) := by
      simp
    rw [e]
    refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
      (Eval.caseCons (a := Val.vtx a) (b := encL s) rfl
        (Eval.letC (vals := [encL s, encL t]) rfl h1 (Eval.ret rfl))), ?_⟩
    simp only [List.length_cons]
    omega

end Generic

/-! ## The best pair so far -/

/-- The best pair so far: nothing, or a set `U` (as a list) with the pair `(x, r)`. -/
abbrev Best (V : Type) := Option (List V × V × V)

/-- The value of a best pair: the empty list, or the one-member list of `(U, (x, r))`. -/
def encBest {V : Type} {n : ℕ} : Best V → Val V n
  | none => .nil
  | some b => .cons (.pair (encL b.1) (.pair (.vtx b.2.1) (.vtx b.2.2))) .nil

/-- The value of the result of step (1): the empty list, or the one-member list of `(x, r)`. -/
def encPick {V : Type} {n : ℕ} : Option (V × V) → Val V n
  | none => .nil
  | some p => .cons (.pair (.vtx p.1) (.vtx p.2)) .nil

/-- The pair without its set. -/
def dropU {V : Type} : Best V → Option (V × V)
  | none => none
  | some b => some b.2

/-- The length of the stored set. -/
def bestLen {V : Type} : Best V → ℕ
  | none => 0
  | some b => b.1.length

/-- The cost of one pair in function 8. -/
def pickW (s : ℕ) : ℕ := 41 * (s + 1) ^ 2 + 4 * s + 20

/-- The end of function 10: drop the stored set. At most 5 steps. -/
theorem pick_tail {V : Type} (n : ℕ) (o : Oracle V) (B : Best V) (ρ : Env V n)
    (h : ρ 2 = encBest B) : ∃ c,
    Eval n o prog ρ
      (.caseL 2 (.ret 2) 3 4 (.letA 5 (.snd 3) (.letA 6 .nil (.letA 7 (.cons 5 6) (.ret 7)))))
      (encPick (dropU B)) c ∧ c ≤ 5 := by
  cases B with
  | none => exact ⟨_, Eval.caseNil h (Eval.ret h), by omega⟩
  | some b =>
    exact ⟨_, Eval.caseCons
      (a := Val.pair (encL b.1) (Val.pair (Val.vtx b.2.1) (Val.vtx b.2.2))) (b := Val.nil) h
      (Eval.letA (w := Val.pair (Val.vtx b.2.1) (Val.vtx b.2.2)) rfl
        (Eval.letA (w := Val.nil) rfl
          (Eval.letA (w := encPick (some b.2)) rfl (Eval.ret rfl)))), by omega⟩

section Graph

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Step (1) of the main loop for one ordered pair, as a function on best pairs. -/
noncomputable def pickStep (S : Finset V) (x : V) (best : Best V) (r : V) : Best V :=
  if G.Adj x r then
    match best with
    | none => some (sortSet (unionIn G S x r), x, r)
    | some b =>
      if (sortSet (unionIn G S x r)).length < b.1.length then
        some (sortSet (unionIn G S x r), x, r)
      else some b
  else best

/-- The best pair after all ordered pairs of `S` have been met in increasing lexicographic
order; a later pair replaces the best pair only when its set is strictly smaller, which breaks
ties by `(x, r)` as in paper.tex 840. -/
noncomputable def pickBest (S : Finset V) : Best V :=
  (sortSet S).foldl (fun b x => (sortSet S).foldl (pickStep G S x) b) none

/-- Step (1) of the main loop (paper.tex 838-840) as a function. -/
noncomputable def pickPure (S : Finset V) : Option (V × V) := dropU (pickBest G S)

theorem unionIn_sub (S : Finset V) (x r : V) : unionIn G S x r ⊆ S := by
  intro v hv
  obtain ⟨s, _, vs⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_inter.mp (region_sub G _ s vs)).1

theorem union_len (S : Finset V) (x r : V) : (sortSet (unionIn G S x r)).length ≤ S.card := by
  have e : (sortSet (unionIn G S x r)).length = (unionIn G S x r).card :=
    Finset.length_sort (· ≤ ·)
  rw [e]
  exact Finset.card_le_card (unionIn_sub G S x r)

/-! ## Functions 8-10 -/

/-- Function 8 folds `pickStep` over the list `rs`, in at most `|rs| pickW(|S|) + 2` steps. -/
theorem pickInner_spec (n : ℕ) (S : Finset V) (x : V) : ∀ (rs : List V) (best : Best V),
    bestLen best ≤ S.card → ∃ c,
      Eval n (oracleOf G) prog
        (argsEnv [encL (sortSet S), Val.vtx x, encBest best, encL rs]) pickInnerBody
        (encBest (rs.foldl (pickStep G S x) best)) c ∧
      c ≤ rs.length * pickW S.card + 2 ∧ bestLen (rs.foldl (pickStep G S x) best) ≤ S.card
  | [], best, hb => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp, hb⟩
  | r :: rest, best, hb => by
    have ar : (rest.length + 1) * pickW S.card = rest.length * pickW S.card + pickW S.card := by
      ring
    have hW : pickW S.card = 41 * (S.card + 1) ^ 2 + 4 * S.card + 20 := rfl
    by_cases hadj : G.Adj x r
    · obtain ⟨cu, hu, bu⟩ := union_spec G n S x r
      have hul := union_len G S x r
      cases best with
      | none =>
        have e : pickStep G S x none r = some (sortSet (unionIn G S x r), x, r) := by
          simp [pickStep, hadj]
        obtain ⟨c1, h1, b1, l1⟩ := pickInner_spec n S x rest
          (some (sortSet (unionIn G S x r), x, r)) hul
        rw [List.foldl_cons, e]
        refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL rest) rfl
          (Eval.letA (w := Val.bool ((oracleOf G).adj x r)) rfl
            (Eval.ifT (congrArg Val.bool (decide_eq_true hadj))
              (Eval.letC (vals := [encL (sortSet S), Val.vtx x, Val.vtx r]) rfl hu
                (Eval.caseNil rfl
                  (Eval.letA (w := Val.pair (Val.vtx x) (Val.vtx r)) rfl
                    (Eval.letA (w := Val.pair (encL (sortSet (unionIn G S x r)))
                        (Val.pair (Val.vtx x) (Val.vtx r))) rfl
                      (Eval.letA (w := Val.nil) rfl
                        (Eval.letA (w := encBest (some (sortSet (unionIn G S x r), x, r))) rfl
                          (Eval.letC (vals := [encL (sortSet S), Val.vtx x,
                              encBest (some (sortSet (unionIn G S x r), x, r)), encL rest])
                            rfl h1 (Eval.ret rfl)))))))))), ?_, l1⟩
        simp only [List.length_cons]
        omega
      | some b =>
        have hb' : b.1.length ≤ S.card := hb
        obtain ⟨cs, hs, bs⟩ := shorter_spec n (oracleOf G) (sortSet (unionIn G S x r)) b.1
        by_cases hlt : (sortSet (unionIn G S x r)).length < b.1.length
        · have e : pickStep G S x (some b) r = some (sortSet (unionIn G S x r), x, r) := by
            simp [pickStep, hadj, hlt]
          obtain ⟨c1, h1, b1, l1⟩ := pickInner_spec n S x rest
            (some (sortSet (unionIn G S x r), x, r)) hul
          rw [decide_eq_true hlt] at hs
          rw [List.foldl_cons, e]
          refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL rest) rfl
            (Eval.letA (w := Val.bool ((oracleOf G).adj x r)) rfl
              (Eval.ifT (congrArg Val.bool (decide_eq_true hadj))
                (Eval.letC (vals := [encL (sortSet S), Val.vtx x, Val.vtx r]) rfl hu
                  (Eval.caseCons
                    (a := Val.pair (encL b.1) (Val.pair (Val.vtx b.2.1) (Val.vtx b.2.2)))
                    (b := Val.nil) rfl
                    (Eval.letA (w := encL b.1) rfl
                      (Eval.letC (vals := [encL (sortSet (unionIn G S x r)), encL b.1]) rfl hs
                        (Eval.ifT rfl
                          (Eval.letA (w := Val.pair (Val.vtx x) (Val.vtx r)) rfl
                            (Eval.letA (w := Val.pair (encL (sortSet (unionIn G S x r)))
                                (Val.pair (Val.vtx x) (Val.vtx r))) rfl
                              (Eval.letA (w := Val.nil) rfl
                                (Eval.letA
                                  (w := encBest (some (sortSet (unionIn G S x r), x, r))) rfl
                                  (Eval.letC (vals := [encL (sortSet S), Val.vtx x,
                                      encBest (some (sortSet (unionIn G S x r), x, r)),
                                      encL rest]) rfl h1 (Eval.ret rfl))))))))))))), ?_, l1⟩
          simp only [List.length_cons]
          omega
        · have e : pickStep G S x (some b) r = some b := by
            simp [pickStep, hadj, hlt]
          obtain ⟨c1, h1, b1, l1⟩ := pickInner_spec n S x rest (some b) hb
          rw [decide_eq_false hlt] at hs
          rw [List.foldl_cons, e]
          refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL rest) rfl
            (Eval.letA (w := Val.bool ((oracleOf G).adj x r)) rfl
              (Eval.ifT (congrArg Val.bool (decide_eq_true hadj))
                (Eval.letC (vals := [encL (sortSet S), Val.vtx x, Val.vtx r]) rfl hu
                  (Eval.caseCons
                    (a := Val.pair (encL b.1) (Val.pair (Val.vtx b.2.1) (Val.vtx b.2.2)))
                    (b := Val.nil) rfl
                    (Eval.letA (w := encL b.1) rfl
                      (Eval.letC (vals := [encL (sortSet (unionIn G S x r)), encL b.1]) rfl hs
                        (Eval.ifF rfl
                          (Eval.letC (vals := [encL (sortSet S), Val.vtx x, encBest (some b),
                              encL rest]) rfl h1 (Eval.ret rfl))))))))), ?_, l1⟩
          simp only [List.length_cons]
          omega
    · have e : pickStep G S x best r = best := by
        simp [pickStep, hadj]
      obtain ⟨c1, h1, b1, l1⟩ := pickInner_spec n S x rest best hb
      rw [List.foldl_cons, e]
      refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL rest) rfl
        (Eval.letA (w := Val.bool ((oracleOf G).adj x r)) rfl
          (Eval.ifF (congrArg Val.bool (decide_eq_false hadj))
            (Eval.letC (vals := [encL (sortSet S), Val.vtx x, encBest best, encL rest]) rfl h1
              (Eval.ret rfl)))), ?_, l1⟩
      simp only [List.length_cons]
      omega

/-- Function 9 runs function 8 for every `x` in `xs`, in at most
`|xs| (|S| pickW(|S|) + 6) + 2` steps. -/
theorem pickOuter_spec (n : ℕ) (S : Finset V) : ∀ (xs : List V) (best : Best V),
    bestLen best ≤ S.card → ∃ c,
      Eval n (oracleOf G) prog (argsEnv [encL (sortSet S), encBest best, encL xs]) pickOuterBody
        (encBest (xs.foldl (fun b x => (sortSet S).foldl (pickStep G S x) b) best)) c ∧
      c ≤ xs.length * (S.card * pickW S.card + 6) + 2
  | [], best, _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | x :: rest, best, hb => by
    obtain ⟨ci, hi, bi, li⟩ := pickInner_spec G n S x (sortSet S) best hb
    obtain ⟨c1, h1, b1⟩ := pickOuter_spec n S rest
      ((sortSet S).foldl (pickStep G S x) best) li
    have hlenS : (sortSet S).length = S.card := Finset.length_sort (· ≤ ·)
    rw [hlenS] at bi
    have ar : (rest.length + 1) * (S.card * pickW S.card + 6) =
        rest.length * (S.card * pickW S.card + 6) + (S.card * pickW S.card + 6) := by ring
    rw [List.foldl_cons]
    refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL rest) rfl
      (Eval.letC (vals := [encL (sortSet S), Val.vtx x, encBest best, encL (sortSet S)]) rfl hi
        (Eval.letC (vals := [encL (sortSet S),
            encBest ((sortSet S).foldl (pickStep G S x) best), encL rest]) rfl h1
          (Eval.ret rfl))), ?_⟩
    simp only [List.length_cons]
    omega

theorem pick_cost_arith (s co ct : ℕ) (h : co ≤ s * (s * pickW s + 6) + 2) (ht : ct ≤ 5) :
    co + ct + 1 + 1 ≤ 81 * (s + 1) ^ 4 := by
  have a_def : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  have hW : pickW s ≤ 65 * (s + 1) ^ 2 := by
    unfold pickW
    omega
  have h1 : s * (s * pickW s + 6) = (s * s) * pickW s + 6 * s := by ring
  have h2 : (s * s) * pickW s ≤ (s + 1) ^ 2 * (65 * (s + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) hW
  have h3 : (s + 1) ^ 2 * (65 * (s + 1) ^ 2) = 65 * ((s + 1) ^ 2 * (s + 1) ^ 2) := by ring
  have h4 : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  have h5 : (s + 1) ^ 2 ≤ (s + 1) ^ 2 * (s + 1) ^ 2 := Nat.le_mul_self _
  omega

/-- paper.tex 1755: on the current vertex set `S` listed in the fixed order, function 10
returns the encoding of `pickPure G S` in at most `81 (|S|+1)^4` steps. No hypothesis on the
graph. -/
theorem pick_spec (n : ℕ) (S : Finset V) : ∃ c,
    Eval n (oracleOf G) prog (argsEnv [encL (sortSet S)]) pickBody (encPick (pickPure G S)) c ∧
      c ≤ 81 * (S.card + 1) ^ 4 := by
  obtain ⟨co, ho, bo⟩ := pickOuter_spec G n S (sortSet S) none (Nat.zero_le _)
  have hlenS : (sortSet S).length = S.card := Finset.length_sort (· ≤ ·)
  rw [hlenS] at bo
  obtain ⟨ct, ht, bt⟩ := pick_tail n (oracleOf G) (pickBest G S)
    (((argsEnv [encL (sortSet S)]).set 1 Val.nil).set 2 (encBest (pickBest G S))) rfl
  refine ⟨_, Eval.letA (w := Val.nil) rfl
    (Eval.letC (vals := [encL (sortSet S), Val.nil, encL (sortSet S)]) rfl ho ht), ?_⟩
  have fin := pick_cost_arith S.card co ct bo bt
  omega

/-- The result and the number of steps of function 10 are unique. -/
theorem pick_unique (n : ℕ) (S : Finset V) (v : Val V n) (c : ℕ)
    (h : Eval n (oracleOf G) prog (argsEnv [encL (sortSet S)]) pickBody v c) :
    v = encPick (pickPure G S) ∧ c ≤ 81 * (S.card + 1) ^ 4 := by
  obtain ⟨c0, h0, b0⟩ := pick_spec G n S
  obtain ⟨e1, e2⟩ := h0.det h
  exact ⟨e1.symm, by omega⟩

/-! ## The fold chooses the pair of the paper -/

/-- `best` is the right answer for the ordered pairs that satisfy `D`. -/
abbrev Good (S : Finset V) (best : Best V) (D : V → V → Prop) : Prop :=
  match best with
  | none => ∀ a b, D a b → ¬ G.Adj a b
  | some t =>
    t.1 = sortSet (unionIn G S t.2.1 t.2.2) ∧ D t.2.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 ∧
      ∀ a b, D a b → G.Adj a b →
        (unionIn G S t.2.1 t.2.2).card < (unionIn G S a b).card ∨
          ((unionIn G S t.2.1 t.2.2).card = (unionIn G S a b).card ∧
            (t.2.1 < a ∨ (t.2.1 = a ∧ t.2.2 ≤ b)))

theorem good_congr (S : Finset V) {best : Best V} {D D' : V → V → Prop}
    (h : ∀ a b, D a b ↔ D' a b) (g : Good G S best D) : Good G S best D' := by
  cases best with
  | none => exact fun a b d => g a b ((h a b).mpr d)
  | some t =>
    obtain ⟨g1, g2, g3, g4⟩ := g
    exact ⟨g1, (h _ _).mp g2, g3, fun a b d => g4 a b ((h a b).mpr d)⟩

/-- Meeting one more pair, later than all pairs met so far, keeps the answer right. -/
theorem good_step (S : Finset V) {best : Best V} {D : V → V → Prop} {x r : V}
    (g : Good G S best D) (before : ∀ a b, D a b → a < x ∨ (a = x ∧ b < r)) :
    Good G S (pickStep G S x best r) (fun a b => D a b ∨ (a = x ∧ b = r)) := by
  by_cases hadj : G.Adj x r
  · cases best with
    | none =>
      rw [show pickStep G S x none r = some (sortSet (unionIn G S x r), x, r) by
        simp [pickStep, hadj]]
      refine ⟨rfl, Or.inr ⟨rfl, rfl⟩, hadj, fun a b d hab => ?_⟩
      rcases d with d | ⟨h1, h2⟩
      · exact absurd hab (g a b d)
      · right
        show (unionIn G S x r).card = (unionIn G S a b).card ∧ (x < a ∨ (x = a ∧ r ≤ b))
        rw [h1, h2]
        exact ⟨rfl, Or.inr ⟨rfl, le_refl r⟩⟩
    | some t =>
      obtain ⟨g1, g2, g3, g4⟩ := g
      have hlen : t.1.length = (unionIn G S t.2.1 t.2.2).card := by
        rw [g1]
        exact Finset.length_sort (· ≤ ·)
      have hlenU : (sortSet (unionIn G S x r)).length = (unionIn G S x r).card :=
        Finset.length_sort (· ≤ ·)
      by_cases hlt : (sortSet (unionIn G S x r)).length < t.1.length
      · rw [show pickStep G S x (some t) r = some (sortSet (unionIn G S x r), x, r) by
          simp [pickStep, hadj, hlt]]
        refine ⟨rfl, Or.inr ⟨rfl, rfl⟩, hadj, fun a b d hab => ?_⟩
        rcases d with d | ⟨h1, h2⟩
        · left
          show (unionIn G S x r).card < (unionIn G S a b).card
          rcases g4 a b d hab with k | ⟨k, _⟩
          · omega
          · omega
        · right
          show (unionIn G S x r).card = (unionIn G S a b).card ∧ (x < a ∨ (x = a ∧ r ≤ b))
          rw [h1, h2]
          exact ⟨rfl, Or.inr ⟨rfl, le_refl r⟩⟩
      · rw [show pickStep G S x (some t) r = some t by simp [pickStep, hadj, hlt]]
        refine ⟨g1, Or.inl g2, g3, fun a b d hab => ?_⟩
        rcases d with d | ⟨h1, h2⟩
        · exact g4 a b d hab
        · rw [h1, h2]
          have bf := before _ _ g2
          have hle : (unionIn G S t.2.1 t.2.2).card ≤ (unionIn G S x r).card := by omega
          rcases Nat.eq_or_lt_of_le hle with e | l
          · right
            refine ⟨e, ?_⟩
            rcases bf with p | ⟨p, q⟩
            · exact Or.inl p
            · exact Or.inr ⟨p, le_of_lt q⟩
          · left
            exact l
  · rw [show pickStep G S x best r = best by simp [pickStep, hadj]]
    cases best with
    | none =>
      intro a b d
      rcases d with d | ⟨h1, h2⟩
      · exact g a b d
      · rw [h1, h2]
        exact hadj
    | some t =>
      obtain ⟨g1, g2, g3, g4⟩ := g
      refine ⟨g1, Or.inl g2, g3, fun a b d hab => ?_⟩
      rcases d with d | ⟨h1, h2⟩
      · exact g4 a b d hab
      · exfalso
        rw [h1, h2] at hab
        exact hadj hab

/-- The pairs met when the outer pass has finished `pre` and the inner pass for `x` has
finished `pre'`. -/
abbrev Din (L pre : List V) (x : V) (pre' : List V) (a b : V) : Prop :=
  b ∈ L ∧ (a ∈ pre ∨ (a = x ∧ b ∈ pre'))

theorem inner_good (S : Finset V) (L : List V) (hL : L.Pairwise (· < ·)) (pre : List V) (x : V)
    (hx : ∀ a, a ∈ pre → a < x) : ∀ (rs pre' : List V) (best : Best V), pre' ++ rs = L →
      Good G S best (Din L pre x pre') →
      Good G S (rs.foldl (pickStep G S x) best) (Din L pre x L)
  | [], pre', best, h, g => by
    rw [List.append_nil] at h
    subst h
    exact g
  | r :: rest, pre', best, h, g => by
    have h' : (pre' ++ [r]) ++ rest = L := by
      rw [List.append_assoc]
      exact h
    have hrL : r ∈ L := by
      rw [← h]
      exact List.mem_append_right _ List.mem_cons_self
    have hr : ∀ b, b ∈ pre' → b < r := by
      intro b hb
      have hL' := hL
      rw [← h] at hL'
      exact (List.pairwise_append.mp hL').2.2 b hb r List.mem_cons_self
    have step := good_step G S (x := x) (r := r) g (fun a b d => by
      rcases d.2 with p | ⟨p, q⟩
      · exact Or.inl (hx a p)
      · exact Or.inr ⟨p, hr b q⟩)
    have g' : Good G S (pickStep G S x best r) (Din L pre x (pre' ++ [r])) :=
      good_congr G S (fun a b => by
        have k : b = r → b ∈ L := fun e => by rw [e]; exact hrL
        simp only [Din, List.mem_append, List.mem_singleton]
        tauto) step
    exact inner_good S L hL pre x hx rest (pre' ++ [r]) (pickStep G S x best r) h' g'

theorem outer_good (S : Finset V) (L : List V) (hL : L.Pairwise (· < ·)) :
    ∀ (xs pre : List V) (best : Best V), pre ++ xs = L →
      Good G S best (fun a b => a ∈ pre ∧ b ∈ L) →
      Good G S (xs.foldl (fun b x => L.foldl (pickStep G S x) b) best)
        (fun a b => a ∈ L ∧ b ∈ L)
  | [], pre, best, h, g => by
    rw [List.append_nil] at h
    subst h
    exact g
  | x :: rest, pre, best, h, g => by
    have hx : ∀ a, a ∈ pre → a < x := by
      intro a ha
      have hL' := hL
      rw [← h] at hL'
      exact (List.pairwise_append.mp hL').2.2 a ha x List.mem_cons_self
    have g0 : Good G S best (Din L pre x []) :=
      good_congr G S (fun a b => by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, Or.inl h1⟩
        · rintro ⟨h2, h1 | ⟨_, h3⟩⟩
          · exact ⟨h1, h2⟩
          · exact absurd h3 (by simp)) g
    have gi := inner_good G S L hL pre x hx L [] best (List.nil_append L) g0
    have g1 : Good G S (L.foldl (pickStep G S x) best) (fun a b => a ∈ pre ++ [x] ∧ b ∈ L) :=
      good_congr G S (fun a b => by
        simp only [Din, List.mem_append, List.mem_singleton]
        tauto) gi
    exact outer_good S L hL rest (pre ++ [x]) (L.foldl (pickStep G S x) best)
      (by rw [List.append_assoc]; exact h) g1

theorem pickBest_good (S : Finset V) :
    Good G S (pickBest G S) (fun a b => a ∈ sortSet S ∧ b ∈ sortSet S) :=
  outer_good G S (sortSet S) (Finset.sortedLT_sort S).pairwise (sortSet S) [] none
    (List.nil_append _) (fun a b d => absurd d.1 (by simp))

/-- paper.tex 838-840: when step (1) returns a pair, it is the ordered pair of adjacent
vertices of the current graph that minimizes (|U(x,r)|, x, r). -/
theorem pickPure_some (S : Finset V) (x r : V) (h : pickPure G S = some (x, r)) :
    IsChosenPair G S x r := by
  have g := pickBest_good G S
  unfold pickPure at h
  cases hB : pickBest G S with
  | none =>
    rw [hB] at h
    simp [dropU] at h
  | some t =>
    rw [hB] at h g
    have e : t.2 = (x, r) := by simpa [dropU] using h
    obtain ⟨g1, g2, g3, g4⟩ := g
    have e1 : t.2.1 = x := by rw [e]
    have e2 : t.2.2 = r := by rw [e]
    rw [e1, e2] at g2 g3 g4
    unfold IsChosenPair
    exact ⟨(Finset.mem_sort (· ≤ ·)).mp g2.1, (Finset.mem_sort (· ≤ ·)).mp g2.2, g3,
      fun a ha b hb hab => g4 a b
        ⟨(Finset.mem_sort (· ≤ ·)).mpr ha, (Finset.mem_sort (· ≤ ·)).mpr hb⟩ hab⟩

/-- paper.tex 839: when step (1) returns nothing, the current graph has no edge (the converse
follows from `pickPure_some`). -/
theorem pickPure_none (S : Finset V) (h : pickPure G S = none) :
    ∀ x, x ∈ S → ∀ r, r ∈ S → ¬ G.Adj x r := by
  have g := pickBest_good G S
  unfold pickPure at h
  cases hB : pickBest G S with
  | none =>
    rw [hB] at g
    exact fun x hx r hr => g x r
      ⟨(Finset.mem_sort (· ≤ ·)).mpr hx, (Finset.mem_sort (· ≤ ·)).mpr hr⟩
  | some t =>
    rw [hB] at h
    simp [dropU] at h

end Graph

end EHFPaper.Lang
