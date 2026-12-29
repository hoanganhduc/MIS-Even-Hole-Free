import Statements.CostFinite
import Statements.CostTrace
import Mathlib.Data.Nat.Log

/-!
# Enumeration of the independent subsets of a bag (paper.tex 323-329)

`bagProg` is a separate table of five functions in the language of `CostLang`. Function 4 gets
a bag as a list `Bl` without repetition and the bound `b` as a list of `b` links. Function 2
takes or skips each member of `Bl` while links are left and hands every complete choice, that
is every sublist of `Bl` with at most `b` members, once to function 3, which tests it for
independence with the adjacency oracle (functions 1 and 0) and keeps it if it is independent.
Like `prog` (`CostFinite`), `bagProg` is a finite table of bounded width (`bagProg_finite`,
`bagProg_width`); the comparison between steps and operations in “The operation-count model” in `CORRESPONDENCE.md` rests on these
two facts, so it applies to `bagProg` as well. Statements:
`CostStatement.bagEnumeration`, `CostStatement.bagEnumerationLog`.
-/

namespace EHFPaper.CostBag

open EHFInterfaces EHFPaper.Lang

/-- Function 0, arguments `a ch`: is `a` adjacent to no member of `ch`? -/
abbrev bagAntiBody : Expr :=
  .caseL 1 (.letA 2 .tt (.ret 2)) 2 3
    (.letA 4 (.adj 0 2)
      (.ifE 4 (.letA 5 .ff (.ret 5)) (.letC 5 0 [0, 3] (.ret 5))))

/-- Function 1, argument `ch`: are the members of `ch` pairwise nonadjacent? -/
abbrev bagIndepBody : Expr :=
  .caseL 0 (.letA 1 .tt (.ret 1)) 1 2
    (.letC 3 0 [1, 2] (.ifE 3 (.letC 4 1 [2] (.ret 4)) (.ret 3)))

/-- Function 2, arguments `cl xs ch acc`: the first member of `xs` is taken into `ch` (using one
link of `cl`) and then skipped; a choice with `cl` or `xs` used up is tried by function 3. -/
abbrev bagEnumBody : Expr :=
  .caseL 0 (.letC 4 3 [2, 3] (.ret 4)) 4 5
    (.caseL 1 (.letC 6 3 [2, 3] (.ret 6)) 6 7
      (.letA 8 (.cons 6 2)
        (.letC 9 2 [5, 7, 8, 3] (.letC 10 2 [0, 7, 2, 9] (.ret 10)))))

/-- Function 3, arguments `ch acc`: the test of one subset; `ch` is put in front of `acc` if its
members are pairwise nonadjacent. -/
abbrev bagTryBody : Expr :=
  .letC 2 1 [0] (.ifE 2 (.letA 3 (.cons 0 1) (.ret 3)) (.ret 1))

/-- Function 4, arguments `Bl bcl`: the enumeration for the bag `Bl` and the bound `|bcl|`. -/
abbrev bagBody : Expr :=
  .letA 2 .nil (.letC 3 2 [1, 0, 2, 2] (.ret 3))

/-- The program of the enumeration: functions 0-4; every other function returns at once. -/
def bagProg : Prog
  | 0 => bagAntiBody
  | 1 => bagIndepBody
  | 2 => bagEnumBody
  | 3 => bagTryBody
  | 4 => bagBody
  | _ => .ret 0

/-- `bagProg` has no body other than "return at once" from number 5 on. -/
theorem bagProg_finite : ∀ f, 5 ≤ f → bagProg f = .ret 0 := by
  intro f hf
  unfold bagProg
  first | rfl | (split <;> first | omega | rfl)

/-- One constant bounds the variable numbers and the numbers of arguments of all bodies. -/
theorem bagProg_width : ∃ A, ∀ f, (bagProg f).width ≤ A :=
  finite_width bagProg 5 bagProg_finite

end EHFPaper.CostBag

namespace EHFPaper.CostStatement

open EHFInterfaces EHFPaper.Lang EHFPaper.CostBag

/-- paper.tex 323-324: enumerating the independent subsets of a bag by trying all subsets of at
most `b` vertices takes `n^O(b)` time. `bagProg` is a finite table of bounded width. For every
graph, every bag given as a list `Bl` without repetition and every `b` (a list of `b` links),
the unique run of function 4 makes exactly `tried.length` calls of function 3 by function 2,
where `tried` lists every subset of the bag with at most `b` vertices once, at most
`(|Bl|+1)^b` of them (events do not record which subset a call receives); its output is the
independent members of `tried`, each once and as a list without repetition (all independent
subsets when `α(bag) ≤ b`), in at most `17 (b+1)^2 (|Bl|+1)^b` and at most
`17 (|Bl|+1)^(3b) ≤ 17 (n+1)^(3b)` steps (`n = |V(G)|`). -/
def bagEnumeration : Prop :=
  (∀ f, 5 ≤ f → bagProg f = Expr.ret 0) ∧ (∃ A, ∀ f, (bagProg f).width ≤ A) ∧
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Bl : List V) (b : ℕ), Bl.Nodup →
    ∃ (out tried : List (List V)) (k : ℕ) (tr : List Ev),
      EvalT (Fintype.card V) (oracleOf G) bagProg 4
        (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) (encLL out) k tr ∧
      (∀ (v : Val V (Fintype.card V)) (k' : ℕ),
        Eval (Fintype.card V) (oracleOf G) bagProg
          (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) v k' →
        v = encLL out ∧ k' = k) ∧
      cnt (Ev.call 2 3) tr = tried.length ∧
      (tried.map List.toFinset).Nodup ∧
      (∀ T : Finset V, T ∈ tried.map List.toFinset ↔ T ⊆ Bl.toFinset ∧ T.card ≤ b) ∧
      tried.length = (Bl.toFinset.powerset.filter (fun T => T.card ≤ b)).card ∧
      tried.length ≤ (Bl.length + 1) ^ b ∧
      out.Sublist tried ∧
      (∀ l : List V, l ∈ out ↔ l ∈ tried ∧ Independent G l.toFinset) ∧
      (∀ l ∈ out, l.Nodup) ∧ (out.map List.toFinset).Nodup ∧
      (∀ T : Finset V, T ∈ out.map List.toFinset ↔
        T ⊆ Bl.toFinset ∧ T.card ≤ b ∧ Independent G T) ∧
      (alpha G Bl.toFinset ≤ b → ∀ T : Finset V,
        T ∈ out.map List.toFinset ↔ T ⊆ Bl.toFinset ∧ Independent G T) ∧
      k ≤ 17 * (b + 1) ^ 2 * (Bl.length + 1) ^ b ∧
      k ≤ 17 * (Bl.length + 1) ^ (3 * b) ∧ k ≤ 17 * (Fintype.card V + 1) ^ (3 * b)

/-- paper.tex 329: with a logarithmic bound on `b` this argument gives only a quasipolynomial
bound. (1) If `|Bl| ≤ n` and `b ≤ c (log₂ n + 1)`, the run of `bagProg` makes at most
`2^(c (log₂ n + 1)^2)` calls of function 3 by function 2 and takes at most
`17 · 2^(3c (log₂ n + 1)^2)` steps. (2) "Only": no polynomial bounds the run; for all `d`, `C`
and `m` there are `n ≥ m` and `b ≤ log₂ n` such that, on every graph and every bag of `n`
vertices, the run makes more than `C (n+1)^d` such calls and takes more than `C (n+1)^d` steps.
Reading: `log₂` is `Nat.log 2`; "a logarithmic bound" is `b ≤ c (log₂ n + 1)` for a constant
`c`. -/
def bagEnumerationLog : Prop :=
  (∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Bl : List V) (b c n : ℕ), Bl.Nodup → Bl.length ≤ n → b ≤ c * (Nat.log 2 n + 1) →
      ∃ (out : List (List V)) (k : ℕ) (tr : List Ev),
        EvalT (Fintype.card V) (oracleOf G) bagProg 4
          (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) (encLL out) k tr ∧
        cnt (Ev.call 2 3) tr ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 2) ∧
        k ≤ 17 * 2 ^ (3 * c * (Nat.log 2 n + 1) ^ 2)) ∧
  ∀ d C m : ℕ, ∃ n b : ℕ, m ≤ n ∧ b ≤ Nat.log 2 n ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Bl : List V), Bl.Nodup → Bl.length = n →
      ∃ (out : List (List V)) (k : ℕ) (tr : List Ev),
        EvalT (Fintype.card V) (oracleOf G) bagProg 4
          (argsEnv [encL Bl, encU (List.replicate b ())]) (bagProg 4) (encLL out) k tr ∧
        C * (n + 1) ^ d < cnt (Ev.call 2 3) tr ∧ C * (n + 1) ^ d < k

end EHFPaper.CostStatement

namespace EHFPaper.CostBag

open EHFInterfaces EHFPaper.Lang

/-! ## What the program computes -/

/-- Is `a` adjacent to no member of the list? -/
def bagAntiL {ι : Type} (o : Oracle ι) (a : ι) : List ι → Bool
  | [] => true
  | y :: t => !o.adj a y && bagAntiL o a t

/-- Are the members of the list pairwise nonadjacent? -/
def bagIndepL {ι : Type} (o : Oracle ι) : List ι → Bool
  | [] => true
  | a :: t => bagAntiL o a t && bagIndepL o t

/-- The test of one subset (function 3). -/
def bagTryL {ι : Type} (o : Oracle ι) (ch : List ι) (acc : List (List ι)) : List (List ι) :=
  bif bagIndepL o ch then ch :: acc else acc

/-- The enumeration (function 2) as a list function. -/
def bagEnumL {ι : Type} (o : Oracle ι) :
    List Unit → List ι → List ι → List (List ι) → List (List ι)
  | [], _, ch, acc => bagTryL o ch acc
  | _ :: _, [], ch, acc => bagTryL o ch acc
  | k :: cl, a :: t, ch, acc => bagEnumL o (k :: cl) t ch (bagEnumL o cl t (a :: ch) acc)

/-- The subsets that function 2 hands to function 3: `ch` together with the members of a
sublist of `xs` with at most `|cl|` members, one entry per such sublist. -/
def bagLeaves {ι : Type} : List Unit → List ι → List ι → List (List ι)
  | [], _, ch => [ch]
  | _ :: _, [], ch => [ch]
  | k :: cl, a :: t, ch => bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch)

theorem bag_enum_nil {ι : Type} (o : Oracle ι) (xs ch : List ι) (acc : List (List ι)) :
    bagEnumL o [] xs ch acc = bagTryL o ch acc := by
  cases xs <;> rfl

theorem bag_leaves_nil {ι : Type} (xs ch : List ι) : bagLeaves [] xs ch = [ch] := by
  cases xs <;> rfl

/-- The enumeration keeps exactly the independent subsets tried, in front of `acc`. -/
theorem bag_enum_eq {ι : Type} (o : Oracle ι) : ∀ (cl : List Unit) (xs ch : List ι)
    (acc : List (List ι)),
    bagEnumL o cl xs ch acc = (bagLeaves cl xs ch).filter (bagIndepL o) ++ acc
  | [], xs, ch, acc => by
    rw [bag_enum_nil, bag_leaves_nil]
    cases h : bagIndepL o ch <;> simp [bagTryL, h]
  | _ :: cl, [], ch, acc => by
    show bagTryL o ch acc = [ch].filter (bagIndepL o) ++ acc
    cases h : bagIndepL o ch <;> simp [bagTryL, h]
  | k :: cl, a :: t, ch, acc => by
    show bagEnumL o (k :: cl) t ch (bagEnumL o cl t (a :: ch) acc) =
      (bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch)).filter (bagIndepL o) ++ acc
    rw [bag_enum_eq o (k :: cl) t ch, bag_enum_eq o cl t (a :: ch), List.filter_append,
      List.append_assoc]

theorem bag_pstep (p q : ℕ) : (p + 1) ^ q + (p + 1) ^ (q + 1) ≤ (p + 1 + 1) ^ (q + 1) := by
  have h : (p + 1) ^ q ≤ (p + 1 + 1) ^ q := Nat.pow_le_pow_left (by omega) q
  calc (p + 1) ^ q + (p + 1) ^ (q + 1) = (p + 1 + 1) * (p + 1) ^ q := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ q := Nat.mul_le_mul_left _ h
    _ = (p + 1 + 1) ^ (q + 1) := by ring

/-- At most `(|xs|+1)^|cl|` subsets are tried. -/
theorem bag_leaves_len {ι : Type} : ∀ (cl : List Unit) (xs ch : List ι),
    (bagLeaves cl xs ch).length ≤ (xs.length + 1) ^ cl.length
  | [], xs, ch => by
    rw [bag_leaves_nil]
    simp
  | _ :: cl, [], ch => by
    show 1 ≤ (0 + 1) ^ (cl.length + 1)
    simp
  | k :: cl, a :: t, ch => by
    have h1 := bag_leaves_len (k :: cl) t ch
    have h2 := bag_leaves_len cl t (a :: ch)
    have pw := bag_pstep t.length cl.length
    show (bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch)).length ≤
      (t.length + 1 + 1) ^ (cl.length + 1)
    rw [List.length_append]
    rw [List.length_cons] at h1
    omega

/-- The sets of the subsets tried: `ch` together with at most `|cl|` members of `xs`. -/
theorem bag_leaves_mem {ι : Type} [DecidableEq ι] : ∀ (cl : List Unit) (xs ch : List ι)
    (T : Finset ι), T ∈ (bagLeaves cl xs ch).map List.toFinset ↔
      ∃ S, S ⊆ xs.toFinset ∧ S.card ≤ cl.length ∧ T = S ∪ ch.toFinset
  | [], xs, ch, T => by
    rw [bag_leaves_nil, List.map_singleton, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · rintro ⟨S, _, hc, rfl⟩
      rw [List.length_nil, Nat.le_zero, Finset.card_eq_zero] at hc
      rw [hc, Finset.empty_union]
  | _ :: cl, [], ch, T => by
    show T ∈ [ch.toFinset] ↔ _
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · rintro ⟨S, hS, _, rfl⟩
      rw [List.toFinset_nil, Finset.subset_empty] at hS
      rw [hS, Finset.empty_union]
  | k :: cl, a :: t, ch, T => by
    show T ∈ (bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch)).map List.toFinset ↔ _
    rw [List.map_append, List.mem_append, bag_leaves_mem (k :: cl) t ch T,
      bag_leaves_mem cl t (a :: ch) T]
    simp only [List.length_cons, List.toFinset_cons]
    constructor
    · rintro (⟨S, hS, hc, rfl⟩ | ⟨S, hS, hc, rfl⟩)
      · exact ⟨S, Finset.Subset.trans hS (Finset.subset_insert a _), hc, rfl⟩
      · refine ⟨insert a S, Finset.insert_subset_insert a hS,
          (Finset.card_insert_le a S).trans (by omega), ?_⟩
        rw [Finset.union_insert, Finset.insert_union]
    · rintro ⟨S, hS, hc, rfl⟩
      by_cases ha : a ∈ S
      · right
        refine ⟨S.erase a, fun x hx => ?_, ?_, ?_⟩
        · have hxS := hS (Finset.mem_of_mem_erase hx)
          rw [Finset.mem_insert] at hxS
          exact hxS.resolve_left (Finset.ne_of_mem_erase hx)
        · have := Finset.card_erase_of_mem ha
          omega
        · rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase ha]
      · left
        refine ⟨S, fun x hx => ?_, hc, rfl⟩
        have hxS := hS hx
        rw [Finset.mem_insert] at hxS
        rcases hxS with e | h
        · rw [e] at hx
          exact absurd hx ha
        · exact h

/-- Every subset is tried once, as a list without repetition. -/
theorem bag_leaves_nodup {ι : Type} [DecidableEq ι] : ∀ (cl : List Unit) (xs ch : List ι),
    xs.Nodup → ch.Nodup → (∀ x ∈ xs, x ∉ ch) →
      (∀ l ∈ bagLeaves cl xs ch, l.Nodup) ∧ ((bagLeaves cl xs ch).map List.toFinset).Nodup
  | [], xs, ch, _, hch, _ => by
    rw [bag_leaves_nil]
    exact ⟨fun l hl => by rw [List.mem_singleton.mp hl]; exact hch, List.nodup_singleton _⟩
  | _ :: cl, [], ch, _, hch, _ => by
    show (∀ l ∈ [ch], l.Nodup) ∧ ([ch].map List.toFinset).Nodup
    exact ⟨fun l hl => by rw [List.mem_singleton.mp hl]; exact hch, List.nodup_singleton _⟩
  | k :: cl, a :: t, ch, hxs, hch, hdis => by
    have hat : a ∉ t := (List.nodup_cons.mp hxs).1
    have ht : t.Nodup := (List.nodup_cons.mp hxs).2
    have hach : a ∉ ch := hdis a List.mem_cons_self
    obtain ⟨n1, m1⟩ := bag_leaves_nodup (k :: cl) t ch ht hch
      (fun x hx => hdis x (List.mem_cons_of_mem a hx))
    obtain ⟨n2, m2⟩ := bag_leaves_nodup cl t (a :: ch) ht (List.nodup_cons.mpr ⟨hach, hch⟩)
      (fun x hx hx' => by
        rcases List.mem_cons.mp hx' with e | e
        · rw [e] at hx
          exact hat hx
        · exact hdis x (List.mem_cons_of_mem a hx) e)
    show (∀ l ∈ bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch), l.Nodup) ∧
      ((bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch)).map List.toFinset).Nodup
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_append.mp hl with h | h
      · exact n1 l h
      · exact n2 l h
    · rw [List.map_append, List.nodup_append]
      refine ⟨m1, m2, fun T h1 T' h2 eT => ?_⟩
      rw [← eT] at h2
      obtain ⟨S1, hS1, _, e1⟩ := (bag_leaves_mem (k :: cl) t ch T).mp h1
      obtain ⟨S2, _, _, e2⟩ := (bag_leaves_mem cl t (a :: ch) T).mp h2
      have haT : a ∈ T := by
        rw [e2]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      rw [e1] at haT
      rcases Finset.mem_union.mp haT with h | h
      · exact hat (List.mem_toFinset.mp (hS1 h))
      · exact hach (List.mem_toFinset.mp h)

/-- The number of subsets tried is the number of subsets with at most `b` members. -/
theorem bag_leaves_count {ι : Type} [DecidableEq ι] (Bl : List ι) (b : ℕ) (h : Bl.Nodup) :
    (bagLeaves (List.replicate b ()) Bl []).length =
      (Bl.toFinset.powerset.filter (fun T => T.card ≤ b)).card := by
  have nd := (bag_leaves_nodup (List.replicate b ()) Bl [] h List.nodup_nil
    (fun _ _ h' => List.not_mem_nil h')).2
  have hc := List.toFinset_card_of_nodup nd
  rw [List.length_map] at hc
  rw [← hc]
  congr 1
  ext T
  rw [List.mem_toFinset, bag_leaves_mem, Finset.mem_filter, Finset.mem_powerset,
    List.length_replicate]
  constructor
  · rintro ⟨S, hS, hcS, rfl⟩
    rw [List.toFinset_nil, Finset.union_empty]
    exact ⟨hS, hcS⟩
  · rintro ⟨hT, hcT⟩
    exact ⟨T, hT, hcT, by rw [List.toFinset_nil, Finset.union_empty]⟩

theorem bag_anti_iff {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) : ∀ t : List V, bagAntiL (oracleOf G) a t = true ↔ ∀ y ∈ t, ¬ G.Adj a y
  | [] => ⟨fun _ y hy => absurd hy List.not_mem_nil, fun _ => rfl⟩
  | y :: t => by
    have ih := bag_anti_iff G a t
    have e : bagAntiL (oracleOf G) a (y :: t) =
        (!decide (G.Adj a y) && bagAntiL (oracleOf G) a t) := rfl
    rw [e, Bool.and_eq_true, ih, List.forall_mem_cons]
    simp

/-- The test of function 1 is independence. -/
theorem bag_indep_iff {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ l : List V,
      bagIndepL (oracleOf G) l = true ↔ Independent G l.toFinset
  | [] => ⟨fun _ => by rw [List.toFinset_nil]; exact independent_empty G, fun _ => rfl⟩
  | a :: t => by
    have ih := bag_indep_iff G t
    have ha := bag_anti_iff G a t
    have e : bagIndepL (oracleOf G) (a :: t) =
        (bagAntiL (oracleOf G) a t && bagIndepL (oracleOf G) t) := rfl
    rw [e, Bool.and_eq_true, ih, ha, List.toFinset_cons]
    constructor
    · rintro ⟨hat, ind⟩ x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy] at hxy
        exact G.irrefl hxy
      · rw [hx] at hxy
        exact hat y (List.mem_toFinset.mp hy) hxy
      · rw [hy] at hxy
        exact hat x (List.mem_toFinset.mp hx) (G.adj_symm hxy)
      · exact ind x hx y hy hxy
    · intro ind
      refine ⟨fun y hy hay => ind a (Finset.mem_insert_self a _) y
        (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hy)) hay, ?_⟩
      exact independent_mono G ind (Finset.subset_insert a _)

/-- Functions 0, 1 and 3: the test of one subset. -/
def bagPTest (f : ℕ) : Bool := f == 0 || f == 1 || f == 3

theorem bag_test_closed : ∀ f, bagPTest f = true → Expr.callsOnly bagPTest (bagProg f) = true := by
  intro f hf
  have h2 : ((f == 0 || f == 1) || f == 3) = true := hf
  rw [Bool.or_eq_true, Bool.or_eq_true] at h2
  rcases h2 with (h | h) | h
  · have e : f = 0 := eq_of_beq h
    subst e
    rfl
  · have e : f = 1 := eq_of_beq h
    subst e
    rfl
  · have e : f = 3 := eq_of_beq h
    subst e
    rfl

theorem bag_cnt22 (l : List Ev) : cnt (Ev.call 2 3) (Ev.call 2 2 :: l) = cnt (Ev.call 2 3) l :=
  cnt_cons_ne (by decide) l

theorem bag_cnt42 (l : List Ev) : cnt (Ev.call 2 3) (Ev.call 4 2 :: l) = cnt (Ev.call 2 3) l :=
  cnt_cons_ne (by decide) l

theorem bag_cnt_le_length (e : Ev) : ∀ tr : List Ev, cnt e tr ≤ tr.length
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := bag_cnt_le_length e l
    rw [cnt_cons, List.length_cons]
    split <;> omega

section Generic

variable {ι : Type} (n : ℕ) (o : Oracle ι)

/-- Function 0, in at most `5 |ch| + 3` steps. -/
theorem bag_anti_spec (a : ι) : ∀ (ch : List ι), ∃ c,
    Eval n o bagProg (argsEnv [Val.vtx a, encL ch]) bagAntiBody (Val.bool (bagAntiL o a ch)) c ∧
      c ≤ 5 * ch.length + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), by simp⟩
  | y :: t => by
    obtain ⟨c1, h1, b1⟩ := bag_anti_spec a t
    cases hb : o.adj a y with
    | true =>
      have e : bagAntiL o a (y :: t) = false := by simp [bagAntiL, hb]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj a y)) rfl
          (Eval.ifT (congrArg Val.bool hb)
            (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have e : bagAntiL o a (y :: t) = bagAntiL o a t := by simp [bagAntiL, hb]
      rw [e]
      refine ⟨_, Eval.caseCons (a := Val.vtx y) (b := encL t) rfl
        (Eval.letA (w := Val.bool (o.adj a y)) rfl
          (Eval.ifF (congrArg Val.bool hb)
            (Eval.letC (vals := [Val.vtx a, encL t]) rfl h1 (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 1, in at most `3 (|ch|+1)^2` steps. -/
theorem bag_indep_spec : ∀ (ch : List ι), ∃ c,
    Eval n o bagProg (argsEnv [encL ch]) bagIndepBody (Val.bool (bagIndepL o ch)) c ∧
      c ≤ 3 * (ch.length + 1) ^ 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), by simp⟩
  | a :: t => by
    obtain ⟨ca, ha, ba⟩ := bag_anti_spec n o a t
    obtain ⟨ci, hi, bi⟩ := bag_indep_spec t
    have sq : ((a :: t).length + 1) ^ 2 = (t.length + 1) ^ 2 + 2 * t.length + 3 := by
      rw [List.length_cons]
      ring
    cases hq : bagAntiL o a t with
    | true =>
      have e : bagIndepL o (a :: t) = bagIndepL o t := by simp [bagIndepL, hq]
      rw [e]
      rw [hq] at ha
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letC (vals := [Val.vtx a, encL t]) rfl ha
          (Eval.ifT rfl (Eval.letC (vals := [encL t]) rfl hi (Eval.ret rfl)))), ?_⟩
      omega
    | false =>
      have e : bagIndepL o (a :: t) = false := by simp [bagIndepL, hq]
      rw [e]
      rw [hq] at ha
      refine ⟨_, Eval.caseCons (a := Val.vtx a) (b := encL t) rfl
        (Eval.letC (vals := [Val.vtx a, encL t]) rfl ha (Eval.ifF rfl (Eval.ret rfl))), ?_⟩
      omega

/-- Function 3, in at most `3 (|ch|+1)^2 + 4` steps. -/
theorem bag_try_spec (ch : List ι) (acc : List (List ι)) : ∃ c,
    Eval n o bagProg (argsEnv [encL ch, encLL acc]) bagTryBody (encLL (bagTryL o ch acc)) c ∧
      c ≤ 3 * (ch.length + 1) ^ 2 + 4 := by
  obtain ⟨ci, hi, bi⟩ := bag_indep_spec n o ch
  cases hq : bagIndepL o ch with
  | true =>
    have e : bagTryL o ch acc = ch :: acc := by simp [bagTryL, hq]
    rw [e]
    rw [hq] at hi
    exact ⟨_, Eval.letC (vals := [encL ch]) rfl hi
      (Eval.ifT rfl (Eval.letA (w := encLL (ch :: acc)) rfl (Eval.ret rfl))), by omega⟩
  | false =>
    have e : bagTryL o ch acc = acc := by simp [bagTryL, hq]
    rw [e]
    rw [hq] at hi
    exact ⟨_, Eval.letC (vals := [encL ch]) rfl hi (Eval.ifF rfl (Eval.ret rfl)), by omega⟩

/-- Function 3 with its events: it never makes the event `Ev.call 2 3`. -/
theorem bag_try_specT (ch : List ι) (acc : List (List ι)) : ∃ c tr,
    EvalT n o bagProg 3 (argsEnv [encL ch, encLL acc]) bagTryBody (encLL (bagTryL o ch acc))
      c tr ∧ c ≤ 3 * (ch.length + 1) ^ 2 + 4 ∧ cnt (Ev.call 2 3) tr = 0 := by
  obtain ⟨c, h, hc⟩ := bag_try_spec n o ch acc
  obtain ⟨tr, ht⟩ := h.toEvalT 3
  exact ⟨c, tr, ht, hc, cnt_zero (p := bagPTest) (e := Ev.call 2 3) rfl tr
    (ht.callers bag_test_closed rfl rfl)⟩

/-- Function 2: it calls function 3 once per subset tried and takes at most
`(3 (h+1)^2 + 14)` steps per subset tried, where `|ch| + min |cl| |xs| ≤ h`. -/
theorem bag_enum_specT (h : ℕ) : ∀ (cl : List Unit) (xs ch : List ι) (acc : List (List ι)),
    ch.length + min cl.length xs.length ≤ h → ∃ c tr,
      EvalT n o bagProg 2 (argsEnv [encU cl, encL xs, encL ch, encLL acc]) bagEnumBody
        (encLL (bagEnumL o cl xs ch acc)) c tr ∧
      c + 6 ≤ (3 * (h + 1) ^ 2 + 14) * (bagLeaves cl xs ch).length ∧
      cnt (Ev.call 2 3) tr = (bagLeaves cl xs ch).length
  | [], xs, ch, acc, hh => by
    obtain ⟨ct, tr1, ht, bt, ct0⟩ := bag_try_specT n o ch acc
    have hc : ch.length ≤ h := by
      rw [List.length_nil] at hh
      omega
    have p1 : 3 * (ch.length + 1) ^ 2 ≤ 3 * (h + 1) ^ 2 :=
      Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2)
    rw [bag_enum_nil, bag_leaves_nil]
    refine ⟨_, _, EvalT.caseNil rfl
      (EvalT.letC (vals := [encL ch, encLL acc]) rfl ht (EvalT.ret rfl)), ?_, ?_⟩
    · rw [List.length_singleton, Nat.mul_one]
      omega
    · show cnt (Ev.call 2 3) (Ev.call 2 3 :: (tr1 ++ [])) = 1
      rw [cnt_cons_self, List.append_nil, ct0] <;> omega
  | k :: cl, [], ch, acc, hh => by
    obtain ⟨ct, tr1, ht, bt, ct0⟩ := bag_try_specT n o ch acc
    have hc : ch.length ≤ h := by
      rw [List.length_nil] at hh
      omega
    have p1 : 3 * (ch.length + 1) ^ 2 ≤ 3 * (h + 1) ^ 2 :=
      Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2)
    have e1 : bagEnumL o (k :: cl) [] ch acc = bagTryL o ch acc := rfl
    have e2 : bagLeaves (k :: cl) ([] : List ι) ch = [ch] := rfl
    rw [e1, e2]
    refine ⟨_, _, EvalT.caseCons (a := Val.nil) (b := encU cl) rfl
      (EvalT.caseNil rfl (EvalT.letC (vals := [encL ch, encLL acc]) rfl ht (EvalT.ret rfl))),
      ?_, ?_⟩
    · rw [List.length_singleton, Nat.mul_one]
      omega
    · show cnt (Ev.call 2 3) (Ev.call 2 3 :: (tr1 ++ [])) = 1
      rw [cnt_cons_self, List.append_nil, ct0] <;> omega
  | k :: cl, a :: t, ch, acc, hh => by
    have hh1 : (a :: ch).length + min cl.length t.length ≤ h := by
      simp only [List.length_cons] at hh ⊢
      omega
    have hh2 : ch.length + min (k :: cl).length t.length ≤ h := by
      simp only [List.length_cons] at hh ⊢
      omega
    obtain ⟨c1, tr1, h1, b1, n1⟩ := bag_enum_specT h cl t (a :: ch) acc hh1
    obtain ⟨c2, tr2, h2, b2, n2⟩ :=
      bag_enum_specT h (k :: cl) t ch (bagEnumL o cl t (a :: ch) acc) hh2
    have e : (bagLeaves (k :: cl) (a :: t) ch).length =
        (bagLeaves (k :: cl) t ch).length + (bagLeaves cl t (a :: ch)).length := by
      rw [show bagLeaves (k :: cl) (a :: t) ch =
        bagLeaves (k :: cl) t ch ++ bagLeaves cl t (a :: ch) from rfl, List.length_append]
    have em : (3 * (h + 1) ^ 2 + 14) * (bagLeaves (k :: cl) (a :: t) ch).length =
        (3 * (h + 1) ^ 2 + 14) * (bagLeaves (k :: cl) t ch).length +
          (3 * (h + 1) ^ 2 + 14) * (bagLeaves cl t (a :: ch)).length := by
      rw [e, Nat.mul_add]
    refine ⟨_, _, EvalT.caseCons (a := Val.nil) (b := encU cl) rfl
      (EvalT.caseCons (a := Val.vtx a) (b := encL t) rfl
        (EvalT.letA (w := encL (a :: ch)) rfl
          (EvalT.letC (vals := [encU cl, encL t, encL (a :: ch), encLL acc]) rfl h1
            (EvalT.letC (vals := [encU (k :: cl), encL t, encL ch,
                encLL (bagEnumL o cl t (a :: ch) acc)]) rfl h2 (EvalT.ret rfl))))), ?_, ?_⟩
    · omega
    · show cnt (Ev.call 2 3) ([] ++ Ev.call 2 2 :: (tr1 ++ Ev.call 2 2 :: (tr2 ++ []))) = _
      rw [List.nil_append, bag_cnt22, cnt_append, bag_cnt22, List.append_nil, n1, n2]
      omega

/-- Function 4: the run of the enumeration for the bag `Bl` and the bound `b`. -/
theorem bag_specT (Bl : List ι) (b : ℕ) : ∃ c tr,
    EvalT n o bagProg 4 (argsEnv [encL Bl, encU (List.replicate b ())]) bagBody
      (encLL (bagEnumL o (List.replicate b ()) Bl [] [])) c tr ∧
    c + 3 ≤ (3 * (min b Bl.length + 1) ^ 2 + 14) * (bagLeaves (List.replicate b ()) Bl []).length ∧
    cnt (Ev.call 2 3) tr = (bagLeaves (List.replicate b ()) Bl []).length := by
  obtain ⟨c, tr, h, hc, hcnt⟩ :=
    bag_enum_specT n o (min b Bl.length) (List.replicate b ()) Bl [] [] (by simp)
  refine ⟨_, _, EvalT.letA (w := Val.nil) rfl
    (EvalT.letC (vals := [encU (List.replicate b ()), encL Bl, encL [], encLL []]) rfl h
      (EvalT.ret rfl)), ?_, ?_⟩
  · omega
  · show cnt (Ev.call 2 3) ([] ++ Ev.call 4 2 :: (tr ++ [])) = _
    rw [List.nil_append, bag_cnt42, List.append_nil, hcnt]

end Generic

/-- The run on a graph: subsets tried and steps. -/
theorem bag_run {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Bl : List V) (b : ℕ) : ∃ k tr,
      EvalT (Fintype.card V) (oracleOf G) bagProg 4
        (argsEnv [encL Bl, encU (List.replicate b ())]) bagBody
        (encLL (bagEnumL (oracleOf G) (List.replicate b ()) Bl [] [])) k tr ∧
      cnt (Ev.call 2 3) tr = (bagLeaves (List.replicate b ()) Bl []).length ∧
      (bagLeaves (List.replicate b ()) Bl []).length ≤ (Bl.length + 1) ^ b ∧
      k ≤ 17 * (b + 1) ^ 2 * (Bl.length + 1) ^ b ∧ k ≤ 17 * (Bl.length + 1) ^ (3 * b) := by
  obtain ⟨k, tr, hrun, hk, hcnt⟩ := bag_specT (Fintype.card V) (oracleOf G) Bl b
  have hlen := bag_leaves_len (List.replicate b ()) Bl ([] : List V)
  rw [List.length_replicate] at hlen
  have h1 := Nat.mul_le_mul_left (3 * (min b Bl.length + 1) ^ 2 + 14) hlen
  have hp : (min b Bl.length + 1) ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 3 * (min b Bl.length + 1) ^ 2 + 14 ≤ 17 * (b + 1) ^ 2 := by
    have := Nat.one_le_pow 2 (b + 1) (Nat.succ_pos b)
    omega
  have hp2 : (min b Bl.length + 1) ^ 2 ≤ (Bl.length + 1) ^ (2 * b) := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      simp
    · calc (min b Bl.length + 1) ^ 2 ≤ (Bl.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (Bl.length + 1) ^ (2 * b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 * (min b Bl.length + 1) ^ 2 + 14 ≤ 17 * (Bl.length + 1) ^ (2 * b) := by
    have := Nat.one_le_pow 2 (min b Bl.length + 1) (Nat.succ_pos _)
    omega
  have e : 17 * (Bl.length + 1) ^ (2 * b) * (Bl.length + 1) ^ b =
      17 * (Bl.length + 1) ^ (3 * b) := by ring
  refine ⟨k, tr, hrun, hcnt, hlen,
    (Nat.le_add_right k 3).trans (hk.trans (h1.trans (Nat.mul_le_mul_right _ h2))), ?_⟩
  rw [← e]
  exact (Nat.le_add_right k 3).trans (hk.trans (h1.trans (Nat.mul_le_mul_right _ h3)))

/-- paper.tex 323-324. -/
theorem bagEnumeration_holds : CostStatement.bagEnumeration := by
  refine ⟨bagProg_finite, bagProg_width, ?_⟩
  intro V _ _ G _ Bl b hnd
  obtain ⟨k, tr, hrun, hcnt, hlen, hsteps, hsteps3⟩ := bag_run G Bl b
  have hcount := bag_leaves_count Bl b hnd
  have hnod := bag_leaves_nodup (List.replicate b ()) Bl ([] : List V) hnd List.nodup_nil
    (fun _ _ h => List.not_mem_nil h)
  have hmem : ∀ T : Finset V, T ∈ (bagLeaves (List.replicate b ()) Bl []).map List.toFinset ↔
      T ⊆ Bl.toFinset ∧ T.card ≤ b := by
    intro T
    rw [bag_leaves_mem, List.length_replicate]
    constructor
    · rintro ⟨S, hS, hc, rfl⟩
      rw [List.toFinset_nil, Finset.union_empty]
      exact ⟨hS, hc⟩
    · rintro ⟨hT, hc⟩
      exact ⟨T, hT, hc, by rw [List.toFinset_nil, Finset.union_empty]⟩
  have heq := bag_enum_eq (oracleOf G) (List.replicate b ()) Bl [] []
  rw [List.append_nil] at heq
  have hin : ∀ l : List V, l ∈ bagEnumL (oracleOf G) (List.replicate b ()) Bl [] [] ↔
      l ∈ bagLeaves (List.replicate b ()) Bl [] ∧ Independent G l.toFinset := by
    intro l
    rw [heq, List.mem_filter, bag_indep_iff G]
  have hout : ∀ T : Finset V,
      T ∈ (bagEnumL (oracleOf G) (List.replicate b ()) Bl [] []).map List.toFinset ↔
        T ⊆ Bl.toFinset ∧ T.card ≤ b ∧ Independent G T := by
    intro T
    rw [List.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rw [hin] at hl
      obtain ⟨h1, h2⟩ := (hmem l.toFinset).mp (List.mem_map.mpr ⟨l, hl.1, rfl⟩)
      exact ⟨h1, h2, hl.2⟩
    · rintro ⟨hT, hc, hind⟩
      obtain ⟨l, hl, hlT⟩ := List.mem_map.mp ((hmem T).mpr ⟨hT, hc⟩)
      refine ⟨l, (hin l).mpr ⟨hl, ?_⟩, hlT⟩
      rw [hlT]
      exact hind
  have hcardV : (Bl.length + 1) ^ (3 * b) ≤ (Fintype.card V + 1) ^ (3 * b) :=
    Nat.pow_le_pow_left (by have := hnd.length_le_card; omega) (3 * b)
  refine ⟨_, bagLeaves (List.replicate b ()) Bl [], k, tr, hrun, fun v k' h' => ?_, hcnt,
    hnod.2, hmem, hcount, hlen, ?_, hin, fun l hl => hnod.1 l ((hin l).mp hl).1, ?_, hout,
    fun hα T => ?_, hsteps, hsteps3, hsteps3.trans (Nat.mul_le_mul_left _ hcardV)⟩
  · obtain ⟨e1, e2⟩ := Eval.det hrun.toEval h'
    exact ⟨e1.symm, e2.symm⟩
  · rw [heq]
    exact List.filter_sublist
  · rw [heq]
    exact hnod.2.sublist (List.filter_sublist.map _)
  · rw [hout T]
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, (card_le_alpha G h1 h3).trans hα, h3⟩

/-- `(m+1)^b` and the step bound with `m ≤ n` and `b ≤ c (log₂ n + 1)`. -/
theorem bag_log_bounds (m n b c : ℕ) (hm : m ≤ n) (hb : b ≤ c * (Nat.log 2 n + 1)) :
    (m + 1) ^ b ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 2) ∧
      17 * (b + 1) ^ 2 * (m + 1) ^ b ≤ 17 * 2 ^ (3 * c * (Nat.log 2 n + 1) ^ 2) := by
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n)
  have hb2 : b + 1 ≤ 2 ^ b := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have e2 : (m + 1) ^ b ≤ 2 ^ ((Nat.log 2 n + 1) * b) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) b
  have e1 : (b + 1) ^ 2 ≤ 2 ^ (2 * b) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left hb2 2
  have s2 : (Nat.log 2 n + 1) * b ≤ c * (Nat.log 2 n + 1) ^ 2 := by
    calc (Nat.log 2 n + 1) * b ≤ (Nat.log 2 n + 1) * (c * (Nat.log 2 n + 1)) :=
          Nat.mul_le_mul_left _ hb
      _ = c * (Nat.log 2 n + 1) ^ 2 := by ring
  have t1 : 2 * b ≤ 2 * (c * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left 2 hb
  have t2 : c * (Nat.log 2 n + 1) ≤ c * (Nat.log 2 n + 1) ^ 2 := by
    apply Nat.mul_le_mul_left c
    have h := Nat.pow_le_pow_right (n := Nat.log 2 n + 1) (by omega) (show 1 ≤ 2 by norm_num)
    rwa [Nat.pow_one] at h
  have t3 : 3 * c * (Nat.log 2 n + 1) ^ 2 = 3 * (c * (Nat.log 2 n + 1) ^ 2) := by ring
  have s3 : 2 * b + (Nat.log 2 n + 1) * b ≤ 3 * c * (Nat.log 2 n + 1) ^ 2 := by omega
  refine ⟨e2.trans (Nat.pow_le_pow_right (by norm_num) s2), ?_⟩
  calc 17 * (b + 1) ^ 2 * (m + 1) ^ b ≤ 17 * 2 ^ (2 * b) * 2 ^ ((Nat.log 2 n + 1) * b) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 17 e1) e2
    _ = 17 * 2 ^ (2 * b + (Nat.log 2 n + 1) * b) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ 17 * 2 ^ (3 * c * (Nat.log 2 n + 1) ^ 2) :=
        Nat.mul_le_mul_left 17 (Nat.pow_le_pow_right (by norm_num) s3)

/-- An `N`-set with `N = 2^(4d+4)` has more than `N^d` subsets of `2d+2` members. -/
theorem bag_choose_big (d : ℕ) :
    (2 ^ (4 * d + 4)) ^ d < (2 ^ (4 * d + 4)).choose (2 * d + 2) := by
  have hM : 4 * d + 3 < 2 ^ (4 * d + 3) := Nat.lt_two_pow_self
  have hn : 2 ^ (4 * d + 4) = 2 * 2 ^ (4 * d + 3) := by ring
  have h1 : 2 ^ (4 * d + 3) ≤ 2 ^ (4 * d + 4) + 1 - (2 * d + 2) := by omega
  have h2 := Nat.pow_sub_le_descFactorial (2 ^ (4 * d + 4)) (2 * d + 2)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
  have h4 : (2 * d + 2).factorial ≤ 2 ^ ((2 * d + 2) * (2 * d + 2)) := by
    rw [Nat.pow_mul]
    exact (Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
  by_contra hc
  rw [Nat.not_lt] at hc
  have h5 : (2 ^ (4 * d + 3)) ^ (2 * d + 2) ≤
      2 ^ ((2 * d + 2) * (2 * d + 2)) * (2 ^ (4 * d + 4)) ^ d :=
    (Nat.pow_le_pow_left h1 _).trans (h2.trans (Nat.mul_le_mul h4 hc))
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add] at h5
  have h6 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h5
  have e1 : (4 * d + 3) * (2 * d + 2) = 8 * (d * d) + 14 * d + 6 := by ring
  have e2 : (2 * d + 2) * (2 * d + 2) + (4 * d + 4) * d = 8 * (d * d) + 12 * d + 4 := by ring
  omega

/-- `C (N+1)^d ≤ N^D` when `2d+1 ≤ D`, `C ≤ D` and `D < N`. -/
theorem bag_poly_le (d C D N : ℕ) (hd : 2 * d + 1 ≤ D) (hC : C ≤ D) (hN : D < N) :
    C * (N + 1) ^ d ≤ N ^ D := by
  have hsq : N + 1 ≤ N ^ 2 :=
    calc N + 1 ≤ 2 * N := by omega
      _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
      _ = N ^ 2 := by ring
  have e1 : (N + 1) ^ d ≤ N ^ (2 * d) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hsq d
  calc C * (N + 1) ^ d ≤ N * N ^ (2 * d) := Nat.mul_le_mul (by omega) e1
    _ = N ^ (2 * d + 1) := by ring
    _ ≤ N ^ D := Nat.pow_le_pow_right (by omega) hd

/-- On a bag of `N = 2^(4D+4)` vertices with `b = 2D+2`, the run makes more than `N^D` calls of
function 3 by function 2 and takes more than `N^D` steps. -/
theorem bag_run_big {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (Bl : List V) (hnd : Bl.Nodup)
    (hlen : Bl.length = 2 ^ (4 * D + 4)) :
    ∃ (out : List (List V)) (k : ℕ) (tr : List Ev),
      EvalT (Fintype.card V) (oracleOf G) bagProg 4
        (argsEnv [encL Bl, encU (List.replicate (2 * D + 2) ())]) (bagProg 4) (encLL out) k tr ∧
      (2 ^ (4 * D + 4)) ^ D < cnt (Ev.call 2 3) tr ∧ (2 ^ (4 * D + 4)) ^ D < k := by
  obtain ⟨k, tr, hrun, hcnt, _, _, _⟩ := bag_run G Bl (2 * D + 2)
  have hcount := bag_leaves_count Bl (2 * D + 2) hnd
  have hcard : Bl.toFinset.card = 2 ^ (4 * D + 4) := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hsub : Bl.toFinset.powersetCard (2 * D + 2) ⊆
      Bl.toFinset.powerset.filter (fun T => T.card ≤ 2 * D + 2) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hT.1, hT.2.le⟩
  have hge := Finset.card_le_card hsub
  rw [Finset.card_powersetCard, hcard] at hge
  have hc : (2 ^ (4 * D + 4)) ^ D < cnt (Ev.call 2 3) tr := by
    rw [hcnt, hcount]
    exact lt_of_lt_of_le (bag_choose_big D) hge
  exact ⟨_, k, tr, hrun, hc,
    lt_of_lt_of_le hc ((bag_cnt_le_length _ tr).trans hrun.trace_le)⟩

/-- paper.tex 329. -/
theorem bagEnumerationLog_holds : CostStatement.bagEnumerationLog := by
  refine ⟨?_, ?_⟩
  · intro V _ _ G _ Bl b c n hnd hn hb
    obtain ⟨k, tr, hrun, hcnt, hlen, hk, _⟩ := bag_run G Bl b
    obtain ⟨l1, l2⟩ := bag_log_bounds Bl.length n b c hn hb
    refine ⟨_, k, tr, hrun, ?_, hk.trans l2⟩
    rw [hcnt]
    exact hlen.trans l1
  · intro d C m
    obtain ⟨D, hD⟩ : ∃ D, D = 2 * d + 1 + C + m := ⟨_, rfl⟩
    have h1 : 4 * D + 4 < 2 ^ (4 * D + 4) := Nat.lt_two_pow_self
    have hp := bag_poly_le d C D (2 ^ (4 * D + 4)) (by omega) (by omega) (by omega)
    have hm : m ≤ 2 ^ (4 * D + 4) := by omega
    refine ⟨2 ^ (4 * D + 4), 2 * D + 2, hm, ?_, ?_⟩
    · rw [Nat.log_pow (b := 2) (by norm_num) (4 * D + 4)]
      omega
    · intro V _ _ G _ Bl hnd hlen
      obtain ⟨out, k, tr, hrun, hc, hk⟩ := bag_run_big G D Bl hnd hlen
      exact ⟨out, k, tr, hrun, lt_of_le_of_lt hp hc, lt_of_le_of_lt hp hk⟩

end EHFPaper.CostBag
