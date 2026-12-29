import Statements.CostForest
import Statements.CostPool

/-!
# Operation count of sec:time: the tables of Sec. 3.3 (paper.tex 1844-1910), evaluation

Functions 210-222, 290 and 291 of the program (bodies in `CostProgB`): the first pass that
generates the families of forbidden sets from the roots, the second pass that computes one
entry (score, flag) for every generated set, and the test at the roots.

This file defines the list functions that these program functions compute and proves, on an
arbitrary oracle, that each function evaluates to the encoded result, with a bound on the number
of steps in terms of the actual sizes: `N` bounds the lengths of the lists of vertices and the
number of vertices of the forest, `M` bounds the number of sets stored for one vertex, `TL`
bounds the length of the list of families. Scores are integers of the program; the hypotheses
`EntryOK`, `BackOK` say that the sums that are formed do not exceed `n`.

The mathematical content (the generated sets are those of `Obtained`, the entries are those of
`storedEntry`, the answer is `tableAnswer`) is in `CostTabB`.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace EHFPaper.Lang

open EHFExchange EHFMinimumEdge EHFAvoidance

/-- The program has the functions of the forest and of the tables. -/
structure HasTables (P : Prog) : Prop where
  forest' : HasForest P
  assoc : P 210 = assocBody
  proj : P 211 = projBody
  ins : P 212 = insBody
  genKid : P 213 = genKidBody
  genNode : P 214 = genNodeBody
  forward : P 215 = forwardBody
  init : P 216 = initBody
  sumKids : P 217 = sumKidsBody
  entry : P 218 = entryBody
  rowsFor : P 219 = rowsForBody
  backward : P 220 = backwardBody
  answer : P 221 = answerBody
  tables : P 290 = tablesBody
  look : P 291 = lookBody
  dropLt : P 222 = dropLtBody

/-- The program of the algorithm contains the functions of the tables. -/
theorem prog_hasTables : HasTables prog :=
  ⟨prog_hasForest, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Data and encodings -/

/-- A table row: a set as a list, its score and its flag. -/
abbrev Row (ι : Type) := List ι × ℕ × Bool

/-- An integer of the program; numbers above `n` are cut off at `n` (they do not occur when
the hypotheses `EntryOK`, `BackOK` hold). -/
def numOf {ι : Type} {n : ℕ} (k : ℕ) : Val ι n :=
  .num ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

/-- A list of pairs (vertex, value) as a value. -/
def encA {ι β : Type} {n : ℕ} (enc : β → Val ι n) : List (ι × β) → Val ι n
  | [] => .nil
  | e :: t => .cons (.pair (.vtx e.1) (enc e.2)) (encA enc t)

/-- A pair of lists of vertices as a value. -/
def encNP {ι : Type} {n : ℕ} (p : List ι × List ι) : Val ι n := .pair (encL p.1) (encL p.2)

/-- An entry (score, flag) as a value. -/
def encEnt {ι : Type} {n : ℕ} (x : ℕ × Bool) : Val ι n := .pair (numOf x.1) (.bool x.2)

/-- The result of a search in a table as a value. -/
def encOpt {ι : Type} {n : ℕ} : Option (ℕ × Bool) → Val ι n
  | none => .nil
  | some x => .cons (encEnt x) .nil

/-- A row as a value. -/
def encRowN {ι : Type} {n : ℕ} (row : Row ι) : Val ι n := .pair (encL row.1) (encEnt row.2)

/-- A list of rows as a value. -/
def encRowsN {ι : Type} {n : ℕ} : List (Row ι) → Val ι n
  | [] => .nil
  | row :: t => .cons (encRowN row) (encRowsN t)

/-- The list of the families of the vertices as a value. -/
abbrev encKT {ι : Type} {n : ℕ} (T : List (ι × List (List ι))) : Val ι n := encA encLL T

/-- The list of the tables of the vertices as a value. -/
abbrev encVT {ι : Type} {n : ℕ} (VT : List (ι × List (Row ι))) : Val ι n := encA encRowsN VT

theorem encF_eq {ι : Type} {n : ℕ} : ∀ F : List (ι × List ι × List ι),
    (encF F : Val ι n) = encA encNP F
  | [] => rfl
  | e :: t => congrArg (Val.cons (encNode e)) (encF_eq t)

/-! ## The list functions -/

section Pure

variable {ι : Type} (o : Oracle ι)

/-- Function 210. -/
def assocL {β : Type} (v : ι) (d : β) : List (ι × β) → β
  | [] => d
  | e :: t => bif isEq (o.cmp v e.1) then e.2 else assocL v d t

/-- Function 291. -/
def lookL (K : List ι) : List (Row ι) → Option (ℕ × Bool)
  | [] => none
  | row :: t => bif eqQ o K row.1 then some row.2 else lookL K t

/-- Function 222: the list without its leading members less than `x`. -/
def dropLtL (x : ι) : List ι → List ι
  | [] => []
  | p :: t => bif isLt (o.cmp p x) then dropLtL x t else p :: t

/-- Is `x` the first member of the list? -/
def headEq (x : ι) : List ι → Bool
  | [] => false
  | p :: _ => isEq (o.cmp x p)

/-- Function 211: the merge of the lists `K` and `D`. On increasing lists it keeps the members
of `D` that occur in `K` or, when `e` is set, are adjacent to `v` (`projL_sorted` in
`CostTabB`). -/
def projL (v : ι) (e : Bool) : List ι → List ι → List ι
  | _, [] => []
  | K, x :: t =>
    bif headEq o x (dropLtL o x K) || (e && o.adj v x) then x :: projL v e (dropLtL o x K) t
    else projL v e (dropLtL o x K) t

/-- Function 213: on increasing lists, the sets `P_u(E)` of Eq. (5) for the child with the set
`D = D_u`, for every `P` of the list and every `E ⊆ {v} \ P`, added to `acc` without
repetitions. -/
def genKidL (D : List ι) (v : ι) : List (List ι) → List (List ι) → List (List ι)
  | [], acc => acc
  | K :: t, acc =>
    bif memQ o K v then genKidL D v t (insQ o acc (projL o v false K D))
    else genKidL D v t (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D))

/-- The set `D_u` stored in the forest. -/
def nodeD (F : List (ι × List ι × List ι)) (u : ι) : List ι :=
  (assocL o u (([], []) : List ι × List ι) F).1

/-- Function 214. -/
def genNodeL (F : List (ι × List ι × List ι)) (v : ι) (Ks : List (List ι)) :
    List ι → List (ι × List (List ι)) → List (ι × List (List ι))
  | [], T => T
  | u :: t, T => genNodeL F v Ks t ((u, genKidL o (nodeD o F u) v Ks []) :: T)

/-- Function 215. -/
def forwardL (F : List (ι × List ι × List ι)) :
    List (ι × List ι × List ι) → List (ι × List (List ι)) → List (ι × List (List ι))
  | [], T => T
  | nd :: t, T => forwardL F t (genNodeL o F nd.1 (assocL o nd.1 [] T) nd.2.2 T)

/-- Function 216. -/
def initL : List ι → List (ι × List (List ι))
  | [] => []
  | r :: t => (r, [[]]) :: initL t

/-- Function 217. -/
def sumKidsL (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι))) (v : ι)
    (K : List ι) (e : Bool) : List ι → ℕ × Bool
  | [] => (0, true)
  | u :: t =>
    match lookL o (projL o v e K (nodeD o F u)) (assocL o u [] VT) with
    | none => ((sumKidsL F VT v K e t).1, false)
    | some x => (x.1 + (sumKidsL F VT v K e t).1, x.2 && (sumKidsL F VT v K e t).2)

/-- The end of function 218: the larger of two scores and the flag of a choice attaining it. -/
def contL (s0 : ℕ) (f0 : Bool) (s1 : ℕ) (f1 : Bool) : ℕ × Bool :=
  if s0 < s1 then (s1, f1) else if s0 = s1 then (s0, f0 || f1) else (s0, f0)

/-- The number of steps of the end of function 218. -/
def contCost (s0 s1 : ℕ) : ℕ := if s0 < s1 then 4 else if s0 = s1 then 7 else 6

/-- Function 218. -/
def entryL (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι))) (A : List ι)
    (v : ι) (K : List ι) (kids : List ι) : ℕ × Bool :=
  bif memQ o K v then sumKidsL o F VT v K false kids
  else contL (sumKidsL o F VT v K false kids).1 (sumKidsL o F VT v K false kids).2
    (1 + (sumKidsL o F VT v K true kids).1)
    (bif memQ o A v then false else (sumKidsL o F VT v K true kids).2)

/-- Function 219. -/
def rowsForL (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι))) (A : List ι)
    (v : ι) (kids : List ι) : List (List ι) → List (Row ι)
  | [] => []
  | K :: t => (K, entryL o F VT A v K kids) :: rowsForL F VT A v kids t

/-- Function 220. -/
def backwardL (F : List (ι × List ι × List ι)) (T : List (ι × List (List ι))) (A : List ι) :
    List (ι × List ι × List ι) → List (ι × List (Row ι))
  | [] => []
  | nd :: t =>
    (nd.1, rowsForL o F (backwardL F T A t) A nd.1 nd.2.2 (assocL o nd.1 [] T)) ::
      backwardL F T A t

/-- Function 221. -/
def answerL (VT : List (ι × List (Row ι))) : List ι → Bool
  | [] => true
  | r :: t =>
    match lookL o [] (assocL o r [] VT) with
    | none => false
    | some x => x.2 && answerL VT t

/-- Function 290. -/
def tablesL (U A ord : List ι) : Bool :=
  answerL o
    (backwardL o (forestL o U ord)
      (forwardL o (forestL o U ord) (forestL o U ord) (initL (lastsL (compsL o ord ord)))) A
      (forestL o U ord))
    (lastsL (compsL o ord ord))

/-- The forest has at most `N` vertices and its lists have at most `N` members. -/
def FSmall (N : ℕ) (F : List (ι × List ι × List ι)) : Prop :=
  F.length ≤ N ∧ ∀ e, e ∈ F → e.2.1.length ≤ N ∧ e.2.2.length ≤ N

/-- There are at most `N` tables and each has at most `M` rows. -/
def VSmall (N M : ℕ) (VT : List (ι × List (Row ι))) : Prop :=
  VT.length ≤ N ∧ ∀ e, e ∈ VT → e.2.length ≤ M

/-- The sums formed for the entry at `v` for the set `K` fit: the exclusion sum is at most `n`
and, when `v` is not in `K`, one plus the inclusion sum is at most `n`. -/
def EntryOK (n : ℕ) (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι))) (v : ι)
    (K : List ι) (kids : List ι) : Prop :=
  (sumKidsL o F VT v K false kids).1 ≤ n ∧
    (memQ o K v = false → 1 + (sumKidsL o F VT v K true kids).1 ≤ n)

/-- The sizes met by the first pass are bounded: `TL` for the list of families, `M` for the
number of sets of a family, `N` for the sets. -/
def FwdOK (N M TL : ℕ) (F : List (ι × List ι × List ι)) :
    List (ι × List ι × List ι) → List (ι × List (List ι)) → Prop
  | [], _ => True
  | nd :: t, T =>
    T.length ≤ TL ∧ (assocL o nd.1 [] T).length ≤ M ∧
      (∀ K, K ∈ assocL o nd.1 [] T → K.length ≤ N) ∧
      (∀ u, u ∈ nd.2.2 →
        (genKidL o (nodeD o F u) nd.1 (assocL o nd.1 [] T) []).length ≤ M) ∧
      FwdOK N M TL F t (genNodeL o F nd.1 (assocL o nd.1 [] T) nd.2.2 T)

/-- The sizes and sums met by the second pass are bounded. -/
def BackOK (N M n : ℕ) (F : List (ι × List ι × List ι)) (T : List (ι × List (List ι)))
    (A : List ι) : List (ι × List ι × List ι) → Prop
  | [] => True
  | nd :: t =>
    BackOK N M n F T A t ∧ (assocL o nd.1 [] T).length ≤ M ∧
      ∀ K, K ∈ assocL o nd.1 [] T →
        K.length ≤ N ∧ EntryOK o n F (backwardL o F T A t) nd.1 K nd.2.2

theorem assocL_cases {β : Type} (v : ι) (d : β) : ∀ T : List (ι × β),
    assocL o v d T = d ∨ ∃ e, e ∈ T ∧ assocL o v d T = e.2
  | [] => Or.inl rfl
  | e :: t => by
    cases he : isEq (o.cmp v e.1) with
    | true =>
      refine Or.inr ⟨e, List.mem_cons_self, ?_⟩
      simp only [assocL, he, cond_true]
    | false =>
      have ev : assocL o v d (e :: t) = assocL o v d t := by
        simp only [assocL, he, cond_false]
      rw [ev]
      rcases assocL_cases v d t with h | ⟨e', he', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h⟩

theorem nodeD_len {N : ℕ} {F : List (ι × List ι × List ι)} (hF : FSmall N F) (u : ι) :
    (nodeD o F u).length ≤ N := by
  unfold nodeD
  rcases assocL_cases o u (([], []) : List ι × List ι) F with h | ⟨e, he, h⟩
  · rw [h]
    exact Nat.zero_le _
  · rw [h]
    exact (hF.2 e he).1

theorem rows_len {N M : ℕ} {VT : List (ι × List (Row ι))} (hV : VSmall N M VT) (u : ι) :
    (assocL o u [] VT).length ≤ M := by
  rcases assocL_cases o u ([] : List (Row ι)) VT with h | ⟨e, he, h⟩
  · rw [h]
    exact Nat.zero_le _
  · rw [h]
    exact hV.2 e he

theorem projL_len (v : ι) (e : Bool) : ∀ (D K : List ι), (projL o v e K D).length ≤ D.length
  | [], _ => Nat.le_refl _
  | x :: t, K => by
    have ih := projL_len v e t (dropLtL o x K)
    cases hb : (headEq o x (dropLtL o x K) || (e && o.adj v x)) with
    | true =>
      have ev : projL o v e K (x :: t) = x :: projL o v e (dropLtL o x K) t := by
        simp only [projL, hb, cond_true]
      rw [ev]
      simp only [List.length_cons]
      omega
    | false =>
      have ev : projL o v e K (x :: t) = projL o v e (dropLtL o x K) t := by
        simp only [projL, hb, cond_false]
      rw [ev]
      simp only [List.length_cons]
      omega

theorem insQ_len (acc : List (List ι)) (c : List ι) : acc.length ≤ (insQ o acc c).length := by
  unfold insQ
  cases memLQ o c acc with
  | true => exact Nat.le_refl _
  | false => exact Nat.le_succ _

theorem genKidL_len (D : List ι) (v : ι) : ∀ (Ks acc : List (List ι)),
    acc.length ≤ (genKidL o D v Ks acc).length
  | [], acc => Nat.le_refl _
  | K :: t, acc => by
    cases hq : memQ o K v with
    | true =>
      have ev : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o acc (projL o v false K D)) := by
        simp only [genKidL, hq, cond_true]
      rw [ev]
      exact (insQ_len o acc _).trans (genKidL_len D v t _)
    | false =>
      have ev : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D)) := by
        simp only [genKidL, hq, cond_false]
      rw [ev]
      exact ((insQ_len o acc _).trans (insQ_len o _ _)).trans (genKidL_len D v t _)

theorem rowsForL_len (F : List (ι × List ι × List ι)) (VT : List (ι × List (Row ι)))
    (A : List ι) (v : ι) (kids : List ι) : ∀ Ks : List (List ι),
    (rowsForL o F VT A v kids Ks).length = Ks.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (rowsForL_len F VT A v kids t)

theorem backwardL_len (F : List (ι × List ι × List ι)) (T : List (ι × List (List ι)))
    (A : List ι) : ∀ nodes : List (ι × List ι × List ι),
    (backwardL o F T A nodes).length = nodes.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (backwardL_len F T A t)

theorem backward_small {N M n : ℕ} (F : List (ι × List ι × List ι))
    (T : List (ι × List (List ι))) (A : List ι) : ∀ nodes : List (ι × List ι × List ι),
    nodes.length ≤ N → BackOK o N M n F T A nodes → VSmall N M (backwardL o F T A nodes)
  | [], _, _ => ⟨Nat.zero_le _, fun e he => absurd he (by simp [backwardL])⟩
  | nd :: t, hN, ok => by
    obtain ⟨okt, hM, _⟩ := ok
    simp only [List.length_cons] at hN
    obtain ⟨_, ih⟩ := backward_small F T A t (by omega) okt
    refine ⟨by rw [backwardL_len]; exact hN, ?_⟩
    intro e he
    have he' : e ∈ (nd.1, rowsForL o F (backwardL o F T A t) A nd.1 nd.2.2
        (assocL o nd.1 [] T)) :: backwardL o F T A t := he
    rcases List.mem_cons.mp he' with h | h
    · rw [h]
      show (rowsForL o F (backwardL o F T A t) A nd.1 nd.2.2 (assocL o nd.1 [] T)).length ≤ M
      rw [rowsForL_len]
      exact hM
    · exact ih e h

end Pure

/-! ## The bounds -/

/-- Function 211 on lists with at most `N` members. -/
def pjC (N : ℕ) : ℕ := 21 * N + 2

/-- Function 212 on a family with at most `M` members. -/
def insC (N M : ℕ) : ℕ := M * (6 * N + 9) + 7

/-- Function 213, for one set. -/
def kidC (N M : ℕ) : ℕ := 2 * pjC N + 2 * insC N M + 5 * N + 15

/-- Function 214, for one child. -/
def nodeKC (N M : ℕ) : ℕ := 6 * N + M * kidC N M + 14

/-- Function 291 on a table with at most `M` rows. -/
def lkC (N M : ℕ) : ℕ := M * (6 * N + 12) + 2

/-- Function 217, for one child. -/
def sumC (N M : ℕ) : ℕ := 12 * N + pjC N + lkC N M + 24

/-- Function 218 at a vertex with `k` children. -/
def entC (N M k : ℕ) : ℕ := 2 * (k * sumC N M + 5) + 10 * N + 30

/-! ## Primitives on integers -/

section Atoms

variable {ι : Type} {n : ℕ} {o : Oracle ι}

theorem numOf_eq {k : ℕ} (h : k ≤ n) : (numOf k : Val ι n) = .num ⟨k, Nat.lt_succ_of_le h⟩ := by
  unfold numOf
  congr 1
  exact Fin.ext (Nat.min_eq_left h)

theorem evalZero (ρ : Env ι n) : evalAtom o ρ .zero = some (numOf 0) :=
  (congrArg some (numOf_eq (ι := ι) (Nat.zero_le n))).symm

theorem evalOne (ρ : Env ι n) (h : 1 ≤ n) : evalAtom o ρ .one = some (numOf 1) := by
  have e : evalAtom o ρ .one = some (Val.num ⟨1, Nat.lt_succ_of_le h⟩) := dif_pos h
  rw [e, numOf_eq h]

theorem evalPair {ρ : Env ι n} {x y : ℕ} {a b : Val ι n} (hx : ρ x = a) (hy : ρ y = b) :
    evalAtom o ρ (.pair x y) = some (.pair a b) := by
  show some (Val.pair (ρ x) (ρ y)) = some (Val.pair a b)
  rw [hx, hy]

theorem evalAddFin {ρ : Env ι n} {x y : ℕ} (a b : Fin (n + 1)) (hx : ρ x = .num a)
    (hy : ρ y = .num b) (h : a.val + b.val ≤ n) :
    evalAtom o ρ (.add x y) = some (.num ⟨a.val + b.val, Nat.lt_succ_of_le h⟩) := by
  simp only [evalAtom, hx, hy]
  exact dif_pos h

theorem evalLtFin {ρ : Env ι n} {x y : ℕ} (a b : Fin (n + 1)) (hx : ρ x = .num a)
    (hy : ρ y = .num b) :
    evalAtom o ρ (.nLt x y) = some (.bool (decide (a.val < b.val))) := by
  simp only [evalAtom, hx, hy]

theorem evalEqFin {ρ : Env ι n} {x y : ℕ} (a b : Fin (n + 1)) (hx : ρ x = .num a)
    (hy : ρ y = .num b) :
    evalAtom o ρ (.nEq x y) = some (.bool (decide (a.val = b.val))) := by
  simp only [evalAtom, hx, hy]

theorem evalAddN {ρ : Env ι n} {x y a b : ℕ} (hx : ρ x = numOf a) (hy : ρ y = numOf b)
    (h : a + b ≤ n) : evalAtom o ρ (.add x y) = some (numOf (a + b)) := by
  have ha : a ≤ n := by omega
  have hb : b ≤ n := by omega
  rw [numOf_eq ha] at hx
  rw [numOf_eq hb] at hy
  rw [numOf_eq h]
  exact evalAddFin _ _ hx hy h

theorem evalLtN {ρ : Env ι n} {x y a b : ℕ} (hx : ρ x = numOf a) (hy : ρ y = numOf b)
    (ha : a ≤ n) (hb : b ≤ n) : evalAtom o ρ (.nLt x y) = some (.bool (decide (a < b))) := by
  rw [numOf_eq ha] at hx
  rw [numOf_eq hb] at hy
  exact evalLtFin _ _ hx hy

theorem evalEqN {ρ : Env ι n} {x y a b : ℕ} (hx : ρ x = numOf a) (hy : ρ y = numOf b)
    (ha : a ≤ n) (hb : b ≤ n) : evalAtom o ρ (.nEq x y) = some (.bool (decide (a = b))) := by
  rw [numOf_eq ha] at hx
  rw [numOf_eq hb] at hy
  exact evalEqFin _ _ hx hy

end Atoms

/-! ## Evaluation on an arbitrary oracle -/

section Generic

variable {ι : Type} {n : ℕ} {o : Oracle ι} {P : Prog}

theorem call4 (hP : HasTables P) {ρ : Env ι n} {v : Val ι n} {c : ℕ}
    (h : Eval n o prog ρ memBody v c) : Eval n o P ρ (P 4) v c :=
  lift_call hP.forest'.base (f := 4) (by decide) h

theorem call15 (hP : HasTables P) {ρ : Env ι n} {v : Val ι n} {c : ℕ}
    (h : Eval n o prog ρ eqListBody v c) : Eval n o P ρ (P 15) v c :=
  lift_call hP.forest'.base (f := 15) (by decide) h

theorem call16 (hP : HasTables P) {ρ : Env ι n} {v : Val ι n} {c : ℕ}
    (h : Eval n o prog ρ memListBody v c) : Eval n o P ρ (P 16) v c :=
  lift_call hP.forest'.base (f := 16) (by decide) h

/-- Function 210 computes `assocL`, in at most `6 |T| + 2` steps. -/
theorem assoc_spec (hP : HasTables P) {β : Type} (enc : β → Val ι n) (v : ι) (d : β) :
    ∀ T : List (ι × β), ∃ c,
      Eval n o P (argsEnv [encA enc T, Val.vtx v, enc d]) assocBody
        (enc (assocL o v d T)) c ∧ c ≤ 6 * T.length + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | e :: t => by
    obtain ⟨c1, h1, b1⟩ := assoc_spec hP enc v d t
    have h1' : Eval n o P (argsEnv [encA enc t, Val.vtx v, enc d]) (P 210)
        (enc (assocL o v d t)) c1 := by
      rw [hP.assoc]
      exact h1
    cases he : isEq (o.cmp v e.1) with
    | true =>
      have ev : assocL o v d (e :: t) = e.2 := by
        simp only [assocL, he, cond_true]
      rw [ev]
      refine ⟨_, Eval.caseCons (a := Val.pair (Val.vtx e.1) (enc e.2)) (b := encA enc t) rfl
        (Eval.letA (w := Val.vtx e.1) rfl
          (Eval.letA (w := Val.bool (isEq (o.cmp v e.1))) rfl
            (Eval.ifT (congrArg Val.bool he)
              (Eval.letA (w := enc e.2) rfl (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have ev : assocL o v d (e :: t) = assocL o v d t := by
        simp only [assocL, he, cond_false]
      rw [ev]
      refine ⟨_, Eval.caseCons (a := Val.pair (Val.vtx e.1) (enc e.2)) (b := encA enc t) rfl
        (Eval.letA (w := Val.vtx e.1) rfl
          (Eval.letA (w := Val.bool (isEq (o.cmp v e.1))) rfl
            (Eval.ifF (congrArg Val.bool he)
              (Eval.letC (vals := [encA enc t, Val.vtx v, enc d]) rfl h1'
                (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 291 computes `lookL`: one search in a table takes at most
`rows (6 |K| + 12) + 2` steps (paper.tex 1883-1886). -/
theorem look_spec (hP : HasTables P) (K : List ι) : ∀ rows : List (Row ι), ∃ c,
    Eval n o P (argsEnv [encL K, encRowsN rows]) lookBody (encOpt (lookL o K rows)) c ∧
      c ≤ rows.length * (6 * K.length + 12) + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | row :: t => by
    obtain ⟨c1, h1, b1⟩ := look_spec hP K t
    have h1' : Eval n o P (argsEnv [encL K, encRowsN t]) (P 291) (encOpt (lookL o K t)) c1 := by
      rw [hP.look]
      exact h1
    obtain ⟨ce, he, be⟩ := eqList_spec n o K row.1
    have he' := call15 hP he
    have ar : (t.length + 1) * (6 * K.length + 12) =
        t.length * (6 * K.length + 12) + (6 * K.length + 12) := by ring
    cases hq : eqQ o K row.1 with
    | true =>
      have ev : lookL o K (row :: t) = some row.2 := by
        simp only [lookL, hq, cond_true]
      rw [ev]
      rw [hq] at he'
      refine ⟨_, Eval.caseCons (a := encRowN row) (b := encRowsN t) rfl
        (Eval.letA (w := encL row.1) rfl
          (Eval.letC (vals := [encL K, encL row.1]) rfl he'
            (Eval.ifT rfl
              (Eval.letA (w := encEnt row.2) rfl
                (Eval.letA (w := Val.nil) rfl
                  (Eval.letA (w := encOpt (some row.2)) rfl (Eval.ret rfl))))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have ev : lookL o K (row :: t) = lookL o K t := by
        simp only [lookL, hq, cond_false]
      rw [ev]
      rw [hq] at he'
      refine ⟨_, Eval.caseCons (a := encRowN row) (b := encRowsN t) rfl
        (Eval.letA (w := encL row.1) rfl
          (Eval.letC (vals := [encL K, encL row.1]) rfl he'
            (Eval.ifF rfl
              (Eval.letC (vals := [encL K, encRowsN t]) rfl h1' (Eval.ret rfl))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 222 computes `dropLtL`: 5 steps for every dropped member and at most 4 more. -/
theorem dropLt_spec (hP : HasTables P) (x : ι) : ∀ K : List ι, ∃ c,
    Eval n o P (argsEnv [Val.vtx x, encL K]) dropLtBody (encL (dropLtL o x K)) c ∧
      c + 5 * (dropLtL o x K).length ≤ 5 * K.length + 4
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp [dropLtL]⟩
  | p :: t => by
    obtain ⟨c1, h1, b1⟩ := dropLt_spec hP x t
    have h1' : Eval n o P (argsEnv [Val.vtx x, encL t]) (P 222) (encL (dropLtL o x t)) c1 := by
      rw [hP.dropLt]
      exact h1
    cases hq : isLt (o.cmp p x) with
    | true =>
      have ev : dropLtL o x (p :: t) = dropLtL o x t := by
        simp only [dropLtL, hq, cond_true]
      rw [ev]
      refine ⟨_, Eval.caseCons (a := Val.vtx p) (b := encL t) rfl
        (Eval.letA (w := Val.bool (isLt (o.cmp p x))) rfl
          (Eval.ifT (congrArg Val.bool hq)
            (Eval.letC (vals := [Val.vtx x, encL t]) rfl h1' (Eval.ret rfl)))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have ev : dropLtL o x (p :: t) = p :: t := by
        simp only [dropLtL, hq, cond_false]
      rw [ev]
      refine ⟨_, Eval.caseCons (a := Val.vtx p) (b := encL t) rfl
        (Eval.letA (w := Val.bool (isLt (o.cmp p x))) rfl
          (Eval.ifF (congrArg Val.bool hq) (Eval.ret rfl))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Function 211 computes `projL` by one pass over the two lists: at most
`16 |D| + 5 |K| + 2` steps (paper.tex 1877). -/
theorem proj_spec (hP : HasTables P) (v : ι) (e : Bool) : ∀ (D K : List ι), ∃ c,
    Eval n o P (argsEnv [encL D, encL K, Val.vtx v, Val.bool e]) projBody
      (encL (projL o v e K D)) c ∧ c ≤ 16 * D.length + 5 * K.length + 2
  | [], K => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp only [List.length_nil]; omega⟩
  | x :: t, K => by
    obtain ⟨cd, hd, bd⟩ := dropLt_spec (n := n) (o := o) hP x K
    have hd' : Eval n o P (argsEnv [Val.vtx x, encL K]) (P 222) (encL (dropLtL o x K)) cd := by
      rw [hP.dropLt]
      exact hd
    obtain ⟨cr, hr, br⟩ := proj_spec hP v e t (dropLtL o x K)
    have hr' : Eval n o P (argsEnv [encL t, encL (dropLtL o x K), Val.vtx v, Val.bool e])
        (P 211) (encL (projL o v e (dropLtL o x K) t)) cr := by
      rw [hP.proj]
      exact hr
    have ev : projL o v e K (x :: t) =
        (bif headEq o x (dropLtL o x K) || (e && o.adj v x) then
          x :: projL o v e (dropLtL o x K) t else projL o v e (dropLtL o x K) t) := rfl
    rw [ev]
    generalize hK' : dropLtL o x K = K' at hd' hr' bd br ⊢
    simp only [List.length_cons]
    cases K' with
    | nil =>
      have hh : headEq o x ([] : List ι) = false := rfl
      rw [hh]
      cases e with
      | false =>
        refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL t) rfl
          (Eval.letC (vals := [Val.vtx x, encL K]) rfl hd'
            (Eval.letC (vals := [encL t, encL ([] : List ι), Val.vtx v, Val.bool false]) rfl hr'
              (Eval.caseNil rfl (Eval.ifF rfl (Eval.ret rfl))))), ?_⟩
        omega
      | true =>
        cases ha : o.adj v x with
        | true =>
          refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL t) rfl
            (Eval.letC (vals := [Val.vtx x, encL K]) rfl hd'
              (Eval.letC (vals := [encL t, encL ([] : List ι), Val.vtx v, Val.bool true]) rfl hr'
                (Eval.caseNil rfl
                  (Eval.ifT rfl
                    (Eval.letA (w := Val.bool (o.adj v x)) rfl
                      (Eval.ifT (congrArg Val.bool ha)
                        (Eval.letA (w := encL (x :: projL o v true [] t)) rfl
                          (Eval.ret rfl)))))))), ?_⟩
          omega
        | false =>
          refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL t) rfl
            (Eval.letC (vals := [Val.vtx x, encL K]) rfl hd'
              (Eval.letC (vals := [encL t, encL ([] : List ι), Val.vtx v, Val.bool true]) rfl hr'
                (Eval.caseNil rfl
                  (Eval.ifT rfl
                    (Eval.letA (w := Val.bool (o.adj v x)) rfl
                      (Eval.ifF (congrArg Val.bool ha) (Eval.ret rfl))))))), ?_⟩
          omega
    | cons p K'' =>
      have hh : headEq o x (p :: K'') = isEq (o.cmp x p) := rfl
      rw [hh]
      simp only [List.length_cons] at bd br
      cases hq : isEq (o.cmp x p) with
      | true =>
        refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL t) rfl
          (Eval.letC (vals := [Val.vtx x, encL K]) rfl hd'
            (Eval.letC (vals := [encL t, encL (p :: K''), Val.vtx v, Val.bool e]) rfl hr'
              (Eval.caseCons (a := Val.vtx p) (b := encL K'') rfl
                (Eval.letA (w := Val.bool (isEq (o.cmp x p))) rfl
                  (Eval.ifT (congrArg Val.bool hq)
                    (Eval.letA (w := encL (x :: projL o v e (p :: K'') t)) rfl
                      (Eval.ret rfl))))))), ?_⟩
        omega
      | false =>
        cases e with
        | false =>
          refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL t) rfl
            (Eval.letC (vals := [Val.vtx x, encL K]) rfl hd'
              (Eval.letC (vals := [encL t, encL (p :: K''), Val.vtx v, Val.bool false]) rfl hr'
                (Eval.caseCons (a := Val.vtx p) (b := encL K'') rfl
                  (Eval.letA (w := Val.bool (isEq (o.cmp x p))) rfl
                    (Eval.ifF (congrArg Val.bool hq) (Eval.ifF rfl (Eval.ret rfl))))))), ?_⟩
          omega
        | true =>
          cases ha : o.adj v x with
          | true =>
            refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL t) rfl
              (Eval.letC (vals := [Val.vtx x, encL K]) rfl hd'
                (Eval.letC (vals := [encL t, encL (p :: K''), Val.vtx v, Val.bool true]) rfl hr'
                  (Eval.caseCons (a := Val.vtx p) (b := encL K'') rfl
                    (Eval.letA (w := Val.bool (isEq (o.cmp x p))) rfl
                      (Eval.ifF (congrArg Val.bool hq)
                        (Eval.ifT rfl
                          (Eval.letA (w := Val.bool (o.adj v x)) rfl
                            (Eval.ifT (congrArg Val.bool ha)
                              (Eval.letA (w := encL (x :: projL o v true (p :: K'') t)) rfl
                                (Eval.ret rfl)))))))))), ?_⟩
            omega
          | false =>
            refine ⟨_, Eval.caseCons (a := Val.vtx x) (b := encL t) rfl
              (Eval.letC (vals := [Val.vtx x, encL K]) rfl hd'
                (Eval.letC (vals := [encL t, encL (p :: K''), Val.vtx v, Val.bool true]) rfl hr'
                  (Eval.caseCons (a := Val.vtx p) (b := encL K'') rfl
                    (Eval.letA (w := Val.bool (isEq (o.cmp x p))) rfl
                      (Eval.ifF (congrArg Val.bool hq)
                        (Eval.ifT rfl
                          (Eval.letA (w := Val.bool (o.adj v x)) rfl
                            (Eval.ifF (congrArg Val.bool ha) (Eval.ret rfl))))))))), ?_⟩
            omega

/-- Function 212 computes `insQ`, in at most `|acc| (6 |c| + 9) + 7` steps. -/
theorem ins_spec (hP : HasTables P) (c : List ι) (acc : List (List ι)) : ∃ k,
    Eval n o P (argsEnv [encL c, encLL acc]) insBody (encLL (insQ o acc c)) k ∧
      k ≤ acc.length * (6 * c.length + 9) + 7 := by
  obtain ⟨cm, hm, bm⟩ := memList_spec n o c acc
  have hm' := call16 hP hm
  cases hq : memLQ o c acc with
  | true =>
    have ev : insQ o acc c = acc := by
      simp only [insQ, hq, cond_true]
    rw [ev]
    rw [hq] at hm'
    refine ⟨_, Eval.letC (vals := [encL c, encLL acc]) rfl hm' (Eval.ifT rfl (Eval.ret rfl)), ?_⟩
    omega
  | false =>
    have ev : insQ o acc c = c :: acc := by
      simp only [insQ, hq, cond_false]
    rw [ev]
    rw [hq] at hm'
    refine ⟨_, Eval.letC (vals := [encL c, encLL acc]) rfl hm'
      (Eval.ifF rfl (Eval.letA (w := encLL (c :: acc)) rfl (Eval.ret rfl))), ?_⟩
    omega

theorem pj_le {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) : 16 * a + 5 * b + 2 ≤ pjC N := by
  unfold pjC
  omega

theorem ins_le {N M a b : ℕ} (ha : a ≤ M) (hb : b ≤ N) : a * (6 * b + 9) + 7 ≤ insC N M := by
  have h := Nat.mul_le_mul ha (show 6 * b + 9 ≤ 6 * N + 9 by omega)
  unfold insC
  omega

theorem lk_le {N M a b : ℕ} (ha : a ≤ M) (hb : b ≤ N) : a * (6 * b + 12) + 2 ≤ lkC N M := by
  have h := Nat.mul_le_mul ha (show 6 * b + 12 ≤ 6 * N + 12 by omega)
  unfold lkC
  omega

/-- Function 213 computes `genKidL` in at most `|Ks| · kidC N M + 2` steps, when `D` and the sets
of `Ks` have at most `N` members and the resulting family has at most `M` members. -/
theorem genKid_spec (hP : HasTables P) (N M : ℕ) (D : List ι) (v : ι) (hD : D.length ≤ N) :
    ∀ (Ks acc : List (List ι)), (∀ K, K ∈ Ks → K.length ≤ N) →
      (genKidL o D v Ks acc).length ≤ M → ∃ c,
        Eval n o P (argsEnv [encL D, Val.vtx v, encLL Ks, encLL acc]) genKidBody
          (encLL (genKidL o D v Ks acc)) c ∧ c ≤ Ks.length * kidC N M + 2
  | [], acc, _, _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | K :: t, acc, hK, hlen => by
    have hKN : K.length ≤ N := hK K List.mem_cons_self
    have hKt : ∀ K', K' ∈ t → K'.length ≤ N := fun K' h => hK K' (List.mem_cons_of_mem _ h)
    obtain ⟨cp0, hp0, bp0⟩ := proj_spec (n := n) (o := o) hP v false D K
    obtain ⟨ci0, hi0, bi0⟩ := ins_spec (n := n) (o := o) hP (projL o v false K D) acc
    obtain ⟨cm, hm, bm⟩ := mem_spec n o v K
    have hm' := call4 hP hm
    have hp0' : Eval n o P (argsEnv [encL D, encL K, Val.vtx v, Val.bool false]) (P 211)
        (encL (projL o v false K D)) cp0 := by
      rw [hP.proj]
      exact hp0
    have hi0' : Eval n o P (argsEnv [encL (projL o v false K D), encLL acc]) (P 212)
        (encLL (insQ o acc (projL o v false K D))) ci0 := by
      rw [hP.ins]
      exact hi0
    have ar : (t.length + 1) * kidC N M = t.length * kidC N M + kidC N M := by ring
    have hk : kidC N M = 2 * pjC N + 2 * insC N M + 5 * N + 15 := rfl
    have l0 := projL_len o v false D K
    have l1 := projL_len o v true D K
    have q0 := pj_le hD hKN
    cases hq : memQ o K v with
    | true =>
      have ev : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o acc (projL o v false K D)) := by
        simp only [genKidL, hq, cond_true]
      rw [ev] at hlen ⊢
      rw [hq] at hm'
      obtain ⟨cr, hr, br⟩ := genKid_spec hP N M D v hD t _ hKt hlen
      have hr' : Eval n o P (argsEnv [encL D, Val.vtx v, encLL t,
          encLL (insQ o acc (projL o v false K D))]) (P 213)
          (encLL (genKidL o D v t (insQ o acc (projL o v false K D)))) cr := by
        rw [hP.genKid]
        exact hr
      have la : acc.length ≤ M :=
        ((insQ_len o acc _).trans (genKidL_len o D v t _)).trans hlen
      have r0 := ins_le (N := N) la (l0.trans hD)
      refine ⟨_, Eval.caseCons (a := encL K) (b := encLL t) rfl
        (Eval.letA (w := Val.bool false) rfl
          (Eval.letC (vals := [encL D, encL K, Val.vtx v, Val.bool false]) rfl hp0'
            (Eval.letC (vals := [encL (projL o v false K D), encLL acc]) rfl hi0'
              (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm'
                (Eval.ifT rfl
                  (Eval.letC (vals := [encL D, Val.vtx v, encLL t,
                      encLL (insQ o acc (projL o v false K D))]) rfl hr'
                    (Eval.ret rfl))))))), ?_⟩
      simp only [List.length_cons]
      omega
    | false =>
      have ev : genKidL o D v (K :: t) acc =
          genKidL o D v t (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D)) := by
        simp only [genKidL, hq, cond_false]
      rw [ev] at hlen ⊢
      rw [hq] at hm'
      obtain ⟨cp1, hp1, bp1⟩ := proj_spec (n := n) (o := o) hP v true D K
      obtain ⟨ci1, hi1, bi1⟩ := ins_spec (n := n) (o := o) hP (projL o v true K D)
        (insQ o acc (projL o v false K D))
      have hp1' : Eval n o P (argsEnv [encL D, encL K, Val.vtx v, Val.bool true]) (P 211)
          (encL (projL o v true K D)) cp1 := by
        rw [hP.proj]
        exact hp1
      have hi1' : Eval n o P (argsEnv [encL (projL o v true K D),
          encLL (insQ o acc (projL o v false K D))]) (P 212)
          (encLL (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D))) ci1 := by
        rw [hP.ins]
        exact hi1
      obtain ⟨cr, hr, br⟩ := genKid_spec hP N M D v hD t _ hKt hlen
      have hr' : Eval n o P (argsEnv [encL D, Val.vtx v, encLL t,
          encLL (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D))]) (P 213)
          (encLL (genKidL o D v t
            (insQ o (insQ o acc (projL o v false K D)) (projL o v true K D)))) cr := by
        rw [hP.genKid]
        exact hr
      have la1 : (insQ o acc (projL o v false K D)).length ≤ M :=
        ((insQ_len o _ _).trans (genKidL_len o D v t _)).trans hlen
      have la : acc.length ≤ M := (insQ_len o acc _).trans la1
      have r0 := ins_le (N := N) la (l0.trans hD)
      have r1 := ins_le (N := N) la1 (l1.trans hD)
      refine ⟨_, Eval.caseCons (a := encL K) (b := encLL t) rfl
        (Eval.letA (w := Val.bool false) rfl
          (Eval.letC (vals := [encL D, encL K, Val.vtx v, Val.bool false]) rfl hp0'
            (Eval.letC (vals := [encL (projL o v false K D), encLL acc]) rfl hi0'
              (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm'
                (Eval.ifF rfl
                  (Eval.letA (w := Val.bool true) rfl
                    (Eval.letC (vals := [encL D, encL K, Val.vtx v, Val.bool true]) rfl hp1'
                      (Eval.letC (vals := [encL (projL o v true K D),
                          encLL (insQ o acc (projL o v false K D))]) rfl hi1'
                        (Eval.letC (vals := [encL D, Val.vtx v, encLL t,
                            encLL (insQ o (insQ o acc (projL o v false K D))
                              (projL o v true K D))]) rfl hr'
                          (Eval.ret rfl)))))))))), ?_⟩
      simp only [List.length_cons]
      omega

/-- Under `HasTables P`, `FSmall N F`, at most `M` keys `Ks`, each of length at most `N`, and at
most `M` generated keys for every child, function 214 computes `genNodeL` in at most
`|kids| · nodeKC N M + 2` steps. -/
theorem genNode_spec (hP : HasTables P) (N M : ℕ) (F : List (ι × List ι × List ι)) (v : ι)
    (Ks : List (List ι)) (hF : FSmall N F) (hKs : ∀ K, K ∈ Ks → K.length ≤ N)
    (hM : Ks.length ≤ M) :
    ∀ (kids : List ι) (T : List (ι × List (List ι))),
      (∀ u, u ∈ kids → (genKidL o (nodeD o F u) v Ks []).length ≤ M) → ∃ c,
        Eval n o P (argsEnv [encF F, Val.vtx v, encLL Ks, encL kids, encKT T]) genNodeBody
          (encKT (genNodeL o F v Ks kids T)) c ∧ c ≤ kids.length * nodeKC N M + 2
  | [], T, _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | u :: t, T, hk => by
    obtain ⟨ca, ha, ba⟩ := assoc_spec (n := n) (o := o) hP encNP u (([], []) : List ι × List ι) F
    rw [← encF_eq] at ha
    have ha' : Eval n o P (argsEnv [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
        (P 210) (encNP (assocL o u (([], []) : List ι × List ι) F)) ca := by
      rw [hP.assoc]
      exact ha
    obtain ⟨cg, hg, bg⟩ := genKid_spec (n := n) (o := o) hP N M (nodeD o F u) v
      (nodeD_len o hF u) Ks [] hKs (hk u List.mem_cons_self)
    have hg' : Eval n o P (argsEnv [encL (nodeD o F u), Val.vtx v, encLL Ks, encLL []])
        (P 213) (encLL (genKidL o (nodeD o F u) v Ks [])) cg := by
      rw [hP.genKid]
      exact hg
    obtain ⟨cr, hr, br⟩ := genNode_spec hP N M F v Ks hF hKs hM t
      ((u, genKidL o (nodeD o F u) v Ks []) :: T) (fun w hw => hk w (List.mem_cons_of_mem _ hw))
    have hr' : Eval n o P (argsEnv [encF F, Val.vtx v, encLL Ks, encL t,
        encKT ((u, genKidL o (nodeD o F u) v Ks []) :: T)]) (P 214)
        (encKT (genNodeL o F v Ks t ((u, genKidL o (nodeD o F u) v Ks []) :: T))) cr := by
      rw [hP.genNode]
      exact hr
    have ar : (t.length + 1) * nodeKC N M = t.length * nodeKC N M + nodeKC N M := by ring
    have hn : nodeKC N M = 6 * N + M * kidC N M + 14 := rfl
    have m1 : Ks.length * kidC N M ≤ M * kidC N M := Nat.mul_le_mul_right _ hM
    have fl := hF.1
    refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
      (Eval.letA (w := Val.nil) rfl
        (Eval.letA (w := encNP (([], []) : List ι × List ι)) rfl
          (Eval.letC (vals := [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)]) rfl ha'
            (Eval.letA (w := encL (nodeD o F u)) rfl
              (Eval.letC (vals := [encL (nodeD o F u), Val.vtx v, encLL Ks, encLL []]) rfl hg'
                (Eval.letA (w := Val.pair (Val.vtx u)
                    (encLL (genKidL o (nodeD o F u) v Ks []))) rfl
                  (Eval.letA (w := encKT ((u, genKidL o (nodeD o F u) v Ks []) :: T)) rfl
                    (Eval.letC (vals := [encF F, Val.vtx v, encLL Ks, encL t,
                        encKT ((u, genKidL o (nodeD o F u) v Ks []) :: T)]) rfl hr'
                      (Eval.ret rfl))))))))), ?_⟩
    simp only [List.length_cons]
    omega

/-- Function 215 computes `forwardL`: the first pass. -/
theorem forward_spec (hP : HasTables P) (N M TL : ℕ) (F : List (ι × List ι × List ι))
    (hF : FSmall N F) :
    ∀ (nodes : List (ι × List ι × List ι)) (T : List (ι × List (List ι))),
      FwdOK o N M TL F nodes T → ∃ c,
        Eval n o P (argsEnv [encF F, encF nodes, encKT T]) forwardBody
          (encKT (forwardL o F nodes T)) c ∧
        c ≤ nodes.length * (6 * TL + 13) +
          (nodes.map (fun nd => nd.2.2.length)).sum * nodeKC N M + 2
  | [], T, _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | nd :: t, T, ok => by
    obtain ⟨hT, hM, hK, hkid, hrest⟩ := ok
    obtain ⟨ca, ha, ba⟩ := assoc_spec (n := n) (o := o) hP encLL nd.1 ([] : List (List ι)) T
    have ha' : Eval n o P (argsEnv [encKT T, Val.vtx nd.1, Val.nil]) (P 210)
        (encLL (assocL o nd.1 [] T)) ca := by
      rw [hP.assoc]
      exact ha
    obtain ⟨cg, hg, bg⟩ := genNode_spec (n := n) (o := o) hP N M F nd.1 (assocL o nd.1 [] T)
      hF hK hM nd.2.2 T hkid
    have hg' : Eval n o P (argsEnv [encF F, Val.vtx nd.1, encLL (assocL o nd.1 [] T),
        encL nd.2.2, encKT T]) (P 214)
        (encKT (genNodeL o F nd.1 (assocL o nd.1 [] T) nd.2.2 T)) cg := by
      rw [hP.genNode]
      exact hg
    obtain ⟨cr, hr, br⟩ := forward_spec hP N M TL F hF t _ hrest
    have hr' : Eval n o P (argsEnv [encF F, encF t,
        encKT (genNodeL o F nd.1 (assocL o nd.1 [] T) nd.2.2 T)]) (P 215)
        (encKT (forwardL o F t (genNodeL o F nd.1 (assocL o nd.1 [] T) nd.2.2 T))) cr := by
      rw [hP.forward]
      exact hr
    have ar : (t.length + 1) * (6 * TL + 13) = t.length * (6 * TL + 13) + (6 * TL + 13) := by
      ring
    have ar2 : (nd.2.2.length + (t.map (fun nd => nd.2.2.length)).sum) * nodeKC N M =
        nd.2.2.length * nodeKC N M + (t.map (fun nd => nd.2.2.length)).sum * nodeKC N M := by
      ring
    refine ⟨_, Eval.caseCons (a := encNode nd) (b := encF t) rfl
      (Eval.letA (w := Val.vtx nd.1) rfl
        (Eval.letA (w := Val.pair (encL nd.2.1) (encL nd.2.2)) rfl
          (Eval.letA (w := encL nd.2.2) rfl
            (Eval.letA (w := Val.nil) rfl
              (Eval.letC (vals := [encKT T, Val.vtx nd.1, Val.nil]) rfl ha'
                (Eval.letC (vals := [encF F, Val.vtx nd.1, encLL (assocL o nd.1 [] T),
                    encL nd.2.2, encKT T]) rfl hg'
                  (Eval.letC (vals := [encF F, encF t,
                      encKT (genNodeL o F nd.1 (assocL o nd.1 [] T) nd.2.2 T)]) rfl hr'
                    (Eval.ret rfl)))))))), ?_⟩
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Function 216 computes `initL`, in at most `7 |rs| + 2` steps. -/
theorem init_spec (hP : HasTables P) : ∀ rs : List ι, ∃ c,
    Eval n o P (argsEnv [encL rs]) initBody (encKT (initL rs)) c ∧ c ≤ 7 * rs.length + 2
  | [] => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | r :: t => by
    obtain ⟨c1, h1, b1⟩ := init_spec hP t
    have h1' : Eval n o P (argsEnv [encL t]) (P 216) (encKT (initL t)) c1 := by
      rw [hP.init]
      exact h1
    refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL t) rfl
      (Eval.letC (vals := [encL t]) rfl h1'
        (Eval.letA (w := Val.nil) rfl
          (Eval.letA (w := encLL [[]]) rfl
            (Eval.letA (w := Val.pair (Val.vtx r) (encLL [[]])) rfl
              (Eval.letA (w := encKT ((r, [[]]) :: initL t)) rfl (Eval.ret rfl)))))), ?_⟩
    simp only [List.length_cons]
    omega

/-- Under `HasTables P`, `FSmall N F`, `VSmall N M VT` and `|K| ≤ N`, function 217 computes
`sumKidsL` in at most `|kids| · sumC N M + 5` steps, when the sum does not exceed `n`. -/
theorem sumKids_spec (hP : HasTables P) (N M : ℕ) (F : List (ι × List ι × List ι))
    (VT : List (ι × List (Row ι))) (v : ι) (K : List ι) (e : Bool) (hF : FSmall N F)
    (hV : VSmall N M VT) (hK : K.length ≤ N) :
    ∀ kids : List ι, (sumKidsL o F VT v K e kids).1 ≤ n → ∃ c,
      Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL kids])
        sumKidsBody (encEnt (sumKidsL o F VT v K e kids)) c ∧
      c ≤ kids.length * sumC N M + 5
  | [], _ => ⟨_, Eval.caseNil rfl
      (Eval.letA (w := numOf 0) (evalZero _)
        (Eval.letA (w := Val.bool true) rfl
          (Eval.letA (w := encEnt (0, true)) rfl (Eval.ret rfl)))), by simp⟩
  | u :: t, hb => by
    obtain ⟨ca, ha, ba⟩ := assoc_spec (n := n) (o := o) hP encNP u (([], []) : List ι × List ι) F
    rw [← encF_eq] at ha
    have ha' : Eval n o P (argsEnv [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
        (P 210) (encNP (assocL o u (([], []) : List ι × List ι) F)) ca := by
      rw [hP.assoc]
      exact ha
    obtain ⟨cp, hp, bp⟩ := proj_spec (n := n) (o := o) hP v e (nodeD o F u) K
    have hp' : Eval n o P (argsEnv [encL (nodeD o F u), encL K, Val.vtx v, Val.bool e]) (P 211)
        (encL (projL o v e K (nodeD o F u))) cp := by
      rw [hP.proj]
      exact hp
    obtain ⟨cv, hv, bv⟩ := assoc_spec (n := n) (o := o) hP encRowsN u ([] : List (Row ι)) VT
    have hv' : Eval n o P (argsEnv [encVT VT, Val.vtx u, Val.nil]) (P 210)
        (encRowsN (assocL o u [] VT)) cv := by
      rw [hP.assoc]
      exact hv
    obtain ⟨cl, hl, bl⟩ := look_spec (n := n) (o := o) hP (projL o v e K (nodeD o F u))
      (assocL o u [] VT)
    have hl' : Eval n o P (argsEnv [encL (projL o v e K (nodeD o F u)),
        encRowsN (assocL o u [] VT)]) (P 291)
        (encOpt (lookL o (projL o v e K (nodeD o F u)) (assocL o u [] VT))) cl := by
      rw [hP.look]
      exact hl
    have ar : (t.length + 1) * sumC N M = t.length * sumC N M + sumC N M := by ring
    have hs : sumC N M = 12 * N + pjC N + lkC N M + 24 := rfl
    have dl := nodeD_len o hF u
    have q0 := pj_le dl hK
    have q1 := lk_le (N := N) (rows_len o hV u) ((projL_len o v e (nodeD o F u) K).trans dl)
    have fl := hF.1
    have vl := hV.1
    cases hlk : lookL o (projL o v e K (nodeD o F u)) (assocL o u [] VT) with
    | none =>
      have ev : sumKidsL o F VT v K e (u :: t) = ((sumKidsL o F VT v K e t).1, false) := by
        simp only [sumKidsL, hlk]
      rw [ev] at hb ⊢
      rw [hlk] at hl'
      obtain ⟨cr, hr, br⟩ := sumKids_spec hP N M F VT v K e hF hV hK t hb
      have hr' : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t])
          (P 217) (encEnt (sumKidsL o F VT v K e t)) cr := by
        rw [hP.sumKids]
        exact hr
      refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
        (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t]) rfl hr'
          (Eval.letA (w := Val.nil) rfl
            (Eval.letA (w := encNP (([], []) : List ι × List ι)) rfl
              (Eval.letC (vals := [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
                  rfl ha'
                (Eval.letA (w := encL (nodeD o F u)) rfl
                  (Eval.letC (vals := [encL (nodeD o F u), encL K, Val.vtx v, Val.bool e])
                      rfl hp'
                    (Eval.letC (vals := [encVT VT, Val.vtx u, Val.nil]) rfl hv'
                      (Eval.letC (vals := [encL (projL o v e K (nodeD o F u)),
                          encRowsN (assocL o u [] VT)]) rfl hl'
                        (Eval.letA (w := numOf (sumKidsL o F VT v K e t).1) rfl
                          (Eval.letA (w := Val.bool (sumKidsL o F VT v K e t).2) rfl
                            (Eval.caseNil rfl
                              (Eval.letA (w := Val.bool false) rfl
                                (Eval.letA
                                  (w := encEnt ((sumKidsL o F VT v K e t).1, false)) rfl
                                  (Eval.ret rfl)))))))))))))), ?_⟩
      simp only [List.length_cons]
      omega
    | some x =>
      obtain ⟨s, f⟩ := x
      cases f with
      | true =>
        have ev : sumKidsL o F VT v K e (u :: t) =
            (s + (sumKidsL o F VT v K e t).1, (sumKidsL o F VT v K e t).2) := by
          simp only [sumKidsL, hlk, Bool.true_and]
        rw [ev] at hb ⊢
        rw [hlk] at hl'
        have hb' : s + (sumKidsL o F VT v K e t).1 ≤ n := hb
        obtain ⟨cr, hr, br⟩ := sumKids_spec hP N M F VT v K e hF hV hK t (by omega)
        have hr' : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool e,
            encL t]) (P 217) (encEnt (sumKidsL o F VT v K e t)) cr := by
          rw [hP.sumKids]
          exact hr
        refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
          (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t]) rfl hr'
            (Eval.letA (w := Val.nil) rfl
              (Eval.letA (w := encNP (([], []) : List ι × List ι)) rfl
                (Eval.letC (vals := [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
                    rfl ha'
                  (Eval.letA (w := encL (nodeD o F u)) rfl
                    (Eval.letC (vals := [encL (nodeD o F u), encL K, Val.vtx v, Val.bool e])
                        rfl hp'
                      (Eval.letC (vals := [encVT VT, Val.vtx u, Val.nil]) rfl hv'
                        (Eval.letC (vals := [encL (projL o v e K (nodeD o F u)),
                            encRowsN (assocL o u [] VT)]) rfl hl'
                          (Eval.letA (w := numOf (sumKidsL o F VT v K e t).1) rfl
                            (Eval.letA (w := Val.bool (sumKidsL o F VT v K e t).2) rfl
                              (Eval.caseCons (a := encEnt (s, true)) (b := Val.nil) rfl
                                (Eval.letA (w := numOf s) rfl
                                  (Eval.letA (w := Val.bool true) rfl
                                    (Eval.letA
                                      (w := numOf (s + (sumKidsL o F VT v K e t).1))
                                      (evalAddN rfl rfl hb')
                                      (Eval.ifT rfl
                                        (Eval.letA (w := encEnt
                                            (s + (sumKidsL o F VT v K e t).1,
                                              (sumKidsL o F VT v K e t).2)) rfl
                                          (Eval.ret rfl))))))))))))))))), ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have ev : sumKidsL o F VT v K e (u :: t) =
            (s + (sumKidsL o F VT v K e t).1, false) := by
          simp only [sumKidsL, hlk, Bool.false_and]
        rw [ev] at hb ⊢
        rw [hlk] at hl'
        have hb' : s + (sumKidsL o F VT v K e t).1 ≤ n := hb
        obtain ⟨cr, hr, br⟩ := sumKids_spec hP N M F VT v K e hF hV hK t (by omega)
        have hr' : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool e,
            encL t]) (P 217) (encEnt (sumKidsL o F VT v K e t)) cr := by
          rw [hP.sumKids]
          exact hr
        refine ⟨_, Eval.caseCons (a := Val.vtx u) (b := encL t) rfl
          (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool e, encL t]) rfl hr'
            (Eval.letA (w := Val.nil) rfl
              (Eval.letA (w := encNP (([], []) : List ι × List ι)) rfl
                (Eval.letC (vals := [encF F, Val.vtx u, encNP (([], []) : List ι × List ι)])
                    rfl ha'
                  (Eval.letA (w := encL (nodeD o F u)) rfl
                    (Eval.letC (vals := [encL (nodeD o F u), encL K, Val.vtx v, Val.bool e])
                        rfl hp'
                      (Eval.letC (vals := [encVT VT, Val.vtx u, Val.nil]) rfl hv'
                        (Eval.letC (vals := [encL (projL o v e K (nodeD o F u)),
                            encRowsN (assocL o u [] VT)]) rfl hl'
                          (Eval.letA (w := numOf (sumKidsL o F VT v K e t).1) rfl
                            (Eval.letA (w := Val.bool (sumKidsL o F VT v K e t).2) rfl
                              (Eval.caseCons (a := encEnt (s, false)) (b := Val.nil) rfl
                                (Eval.letA (w := numOf s) rfl
                                  (Eval.letA (w := Val.bool false) rfl
                                    (Eval.letA
                                      (w := numOf (s + (sumKidsL o F VT v K e t).1))
                                      (evalAddN rfl rfl hb')
                                      (Eval.ifF rfl
                                        (Eval.letA (w := Val.bool false) rfl
                                          (Eval.letA (w := encEnt
                                              (s + (sumKidsL o F VT v K e t).1, false)) rfl
                                            (Eval.ret rfl)))))))))))))))))), ?_⟩
        simp only [List.length_cons]
        omega

theorem contCost_le (s0 s1 : ℕ) : contCost s0 s1 ≤ 7 := by
  unfold contCost
  split
  · omega
  · split <;> omega

/-- The end of function 218 computes `contL`, in `contCost` steps. -/
theorem cont_spec (hP : HasTables P) {ρ : Env ι n} {s0 s1 : ℕ} {f0 f1 : Bool}
    (h16 : ρ 16 = numOf s0) (h13 : ρ 13 = numOf s1) (h17 : ρ 17 = Val.bool f0)
    (h18 : ρ 18 = Val.bool f1) (b0 : s0 ≤ n) (b1 : s1 ≤ n) :
    Eval n o P ρ entryCont (encEnt (contL s0 f0 s1 f1)) (contCost s0 s1) := by
  have lt : evalAtom o ρ (.nLt 16 13) = some (Val.bool (decide (s0 < s1))) :=
    evalLtN h16 h13 b0 b1
  by_cases h : s0 < s1
  · have ev : contL s0 f0 s1 f1 = (s1, f1) := by
      simp only [contL, if_pos h]
    have ec : contCost s0 s1 = 4 := by
      simp only [contCost, if_pos h]
    rw [ev, ec]
    exact Eval.letA (w := Val.bool (decide (s0 < s1))) lt
      (Eval.ifT (congrArg Val.bool (decide_eq_true h))
        (Eval.letA (w := encEnt (s1, f1)) (evalPair h13 h18) (Eval.ret rfl)))
  · have eq : evalAtom o (ρ.set 19 (Val.bool (decide (s0 < s1)))) (.nEq 16 13) =
        some (Val.bool (decide (s0 = s1))) := evalEqN h16 h13 b0 b1
    by_cases h2 : s0 = s1
    · have ec : contCost s0 s1 = 7 := by
        simp only [contCost, if_neg h, if_pos h2]
      rw [ec]
      cases f0 with
      | true =>
        have ev : contL s0 true s1 f1 = (s0, true) := by
          simp only [contL, if_neg h, if_pos h2, Bool.true_or]
        rw [ev]
        exact Eval.letA (w := Val.bool (decide (s0 < s1))) lt
          (Eval.ifF (congrArg Val.bool (decide_eq_false h))
            (Eval.letA (w := Val.bool (decide (s0 = s1))) eq
              (Eval.ifT (congrArg Val.bool (decide_eq_true h2))
                (Eval.ifT h17
                  (Eval.letA (w := encEnt (s0, true)) (evalPair h16 h17) (Eval.ret rfl))))))
      | false =>
        have ev : contL s0 false s1 f1 = (s0, f1) := by
          simp only [contL, if_neg h, if_pos h2, Bool.false_or]
        rw [ev]
        exact Eval.letA (w := Val.bool (decide (s0 < s1))) lt
          (Eval.ifF (congrArg Val.bool (decide_eq_false h))
            (Eval.letA (w := Val.bool (decide (s0 = s1))) eq
              (Eval.ifT (congrArg Val.bool (decide_eq_true h2))
                (Eval.ifF h17
                  (Eval.letA (w := encEnt (s0, f1)) (evalPair h16 h18) (Eval.ret rfl))))))
    · have ev : contL s0 f0 s1 f1 = (s0, f0) := by
        simp only [contL, if_neg h, if_neg h2]
      have ec : contCost s0 s1 = 6 := by
        simp only [contCost, if_neg h, if_neg h2]
      rw [ev, ec]
      exact Eval.letA (w := Val.bool (decide (s0 < s1))) lt
        (Eval.ifF (congrArg Val.bool (decide_eq_false h))
          (Eval.letA (w := Val.bool (decide (s0 = s1))) eq
            (Eval.ifF (congrArg Val.bool (decide_eq_false h2))
              (Eval.letA (w := encEnt (s0, f0)) (evalPair h16 h17) (Eval.ret rfl)))))

/-- Function 218 computes `entryL`, in at most `entC N M k` steps at a vertex with `k`
children. -/
theorem entry_spec (hP : HasTables P) (N M : ℕ) (F : List (ι × List ι × List ι))
    (VT : List (ι × List (Row ι))) (A : List ι) (v : ι) (K kids : List ι) (hF : FSmall N F)
    (hV : VSmall N M VT) (hA : A.length ≤ N) (hK : K.length ≤ N)
    (ok : EntryOK o n F VT v K kids) : ∃ c,
    Eval n o P (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL K, encL kids]) entryBody
      (encEnt (entryL o F VT A v K kids)) c ∧ c ≤ entC N M kids.length := by
  obtain ⟨c0, h0, b0⟩ := sumKids_spec (n := n) (o := o) hP N M F VT v K false hF hV hK kids ok.1
  have h0' : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool false,
      encL kids]) (P 217) (encEnt (sumKidsL o F VT v K false kids)) c0 := by
    rw [hP.sumKids]
    exact h0
  obtain ⟨cm, hm, bm⟩ := mem_spec n o v K
  have hm' := call4 hP hm
  have he : entC N M kids.length = 2 * (kids.length * sumC N M + 5) + 10 * N + 30 := rfl
  cases hq : memQ o K v with
  | true =>
    have ev : entryL o F VT A v K kids = sumKidsL o F VT v K false kids := by
      simp only [entryL, hq, cond_true]
    rw [ev]
    rw [hq] at hm'
    refine ⟨_, Eval.letA (w := Val.bool false) rfl
      (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
          rfl h0'
        (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm' (Eval.ifT rfl (Eval.ret rfl)))), ?_⟩
    omega
  | false =>
    have hb1 := ok.2 hq
    rw [hq] at hm'
    obtain ⟨c1, h1, b1⟩ := sumKids_spec (n := n) (o := o) hP N M F VT v K true hF hV hK kids
      (by omega)
    have h1' : Eval n o P (argsEnv [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
        encL kids]) (P 217) (encEnt (sumKidsL o F VT v K true kids)) c1 := by
      rw [hP.sumKids]
      exact h1
    obtain ⟨ca, hma, bma⟩ := mem_spec n o v A
    have hma' := call4 hP hma
    have cc := contCost_le (sumKidsL o F VT v K false kids).1
      (1 + (sumKidsL o F VT v K true kids).1)
    cases hqa : memQ o A v with
    | true =>
      have ev : entryL o F VT A v K kids =
          contL (sumKidsL o F VT v K false kids).1 (sumKidsL o F VT v K false kids).2
            (1 + (sumKidsL o F VT v K true kids).1) false := by
        simp only [entryL, hq, hqa, cond_true, cond_false]
      rw [ev]
      rw [hqa] at hma'
      refine ⟨_, Eval.letA (w := Val.bool false) rfl
        (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
            rfl h0'
          (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm'
            (Eval.ifF rfl
              (Eval.letA (w := Val.bool true) rfl
                (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
                    encL kids]) rfl h1'
                  (Eval.letA (w := numOf 1) (evalOne _ (by omega))
                    (Eval.letA (w := numOf (sumKidsL o F VT v K true kids).1) rfl
                      (Eval.letA (w := numOf (1 + (sumKidsL o F VT v K true kids).1))
                          (evalAddN rfl rfl hb1)
                        (Eval.letA (w := Val.bool (sumKidsL o F VT v K true kids).2) rfl
                          (Eval.letC (vals := [Val.vtx v, encL A]) rfl hma'
                            (Eval.letA (w := numOf (sumKidsL o F VT v K false kids).1) rfl
                              (Eval.letA (w := Val.bool (sumKidsL o F VT v K false kids).2)
                                  rfl
                                (Eval.ifT rfl
                                  (Eval.letA (w := Val.bool false) rfl
                                    (cont_spec hP rfl rfl rfl rfl ok.1 hb1))))))))))))))), ?_⟩
      omega
    | false =>
      have ev : entryL o F VT A v K kids =
          contL (sumKidsL o F VT v K false kids).1 (sumKidsL o F VT v K false kids).2
            (1 + (sumKidsL o F VT v K true kids).1) (sumKidsL o F VT v K true kids).2 := by
        simp only [entryL, hq, hqa, cond_false]
      rw [ev]
      rw [hqa] at hma'
      refine ⟨_, Eval.letA (w := Val.bool false) rfl
        (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool false, encL kids])
            rfl h0'
          (Eval.letC (vals := [Val.vtx v, encL K]) rfl hm'
            (Eval.ifF rfl
              (Eval.letA (w := Val.bool true) rfl
                (Eval.letC (vals := [encF F, encVT VT, Val.vtx v, encL K, Val.bool true,
                    encL kids]) rfl h1'
                  (Eval.letA (w := numOf 1) (evalOne _ (by omega))
                    (Eval.letA (w := numOf (sumKidsL o F VT v K true kids).1) rfl
                      (Eval.letA (w := numOf (1 + (sumKidsL o F VT v K true kids).1))
                          (evalAddN rfl rfl hb1)
                        (Eval.letA (w := Val.bool (sumKidsL o F VT v K true kids).2) rfl
                          (Eval.letC (vals := [Val.vtx v, encL A]) rfl hma'
                            (Eval.letA (w := numOf (sumKidsL o F VT v K false kids).1) rfl
                              (Eval.letA (w := Val.bool (sumKidsL o F VT v K false kids).2)
                                  rfl
                                (Eval.ifF rfl
                                  (Eval.letA
                                      (w := Val.bool (sumKidsL o F VT v K true kids).2) rfl
                                    (cont_spec hP rfl rfl rfl rfl ok.1 hb1))))))))))))))), ?_⟩
      omega

/-- Under `HasTables P`, `FSmall N F`, `VSmall N M VT`, `|A| ≤ N`, and `|K| ≤ N` and
`EntryOK o n F VT v K kids` for every key `K` of `Ks`, function 219 computes `rowsForL` in at most
`|Ks| (entC N M k + 6) + 2` steps, where `k` is the number of children. -/
theorem rowsFor_spec (hP : HasTables P) (N M : ℕ) (F : List (ι × List ι × List ι))
    (VT : List (ι × List (Row ι))) (A : List ι) (v : ι) (kids : List ι) (hF : FSmall N F)
    (hV : VSmall N M VT) (hA : A.length ≤ N) :
    ∀ Ks : List (List ι), (∀ K, K ∈ Ks → K.length ≤ N ∧ EntryOK o n F VT v K kids) → ∃ c,
      Eval n o P (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL kids, encLL Ks])
        rowsForBody (encRowsN (rowsForL o F VT A v kids Ks)) c ∧
      c ≤ Ks.length * (entC N M kids.length + 6) + 2
  | [], _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | K :: t, hK => by
    obtain ⟨cr, hr, br⟩ := rowsFor_spec hP N M F VT A v kids hF hV hA t
      (fun K' h => hK K' (List.mem_cons_of_mem _ h))
    have hr' : Eval n o P (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL kids, encLL t])
        (P 219) (encRowsN (rowsForL o F VT A v kids t)) cr := by
      rw [hP.rowsFor]
      exact hr
    obtain ⟨ce, he, be⟩ := entry_spec (n := n) (o := o) hP N M F VT A v K kids hF hV hA
      (hK K List.mem_cons_self).1 (hK K List.mem_cons_self).2
    have he' : Eval n o P (argsEnv [encF F, encVT VT, encL A, Val.vtx v, encL K, encL kids])
        (P 218) (encEnt (entryL o F VT A v K kids)) ce := by
      rw [hP.entry]
      exact he
    have ar : (t.length + 1) * (entC N M kids.length + 6) =
        t.length * (entC N M kids.length + 6) + (entC N M kids.length + 6) := by ring
    refine ⟨_, Eval.caseCons (a := encL K) (b := encLL t) rfl
      (Eval.letC (vals := [encF F, encVT VT, encL A, Val.vtx v, encL kids, encLL t]) rfl hr'
        (Eval.letC (vals := [encF F, encVT VT, encL A, Val.vtx v, encL K, encL kids]) rfl he'
          (Eval.letA (w := encRowN (K, entryL o F VT A v K kids)) rfl
            (Eval.letA (w := encRowsN ((K, entryL o F VT A v K kids) ::
                rowsForL o F VT A v kids t)) rfl (Eval.ret rfl))))), ?_⟩
    simp only [List.length_cons]
    omega

/-- Function 220 computes `backwardL`: the second pass. -/
theorem backward_spec (hP : HasTables P) (N M TL : ℕ) (F : List (ι × List ι × List ι))
    (T : List (ι × List (List ι))) (A : List ι) (hF : FSmall N F) (hT : T.length ≤ TL)
    (hA : A.length ≤ N) :
    ∀ nodes : List (ι × List ι × List ι), nodes.length ≤ N → BackOK o N M n F T A nodes →
      ∃ c, Eval n o P (argsEnv [encF F, encKT T, encL A, encF nodes]) backwardBody
          (encVT (backwardL o F T A nodes)) c ∧
        c ≤ nodes.length * (6 * TL + 15 + M * (10 * N + 46)) +
          (nodes.map (fun nd => nd.2.2.length)).sum * (2 * (M * sumC N M)) + 2
  | [], _, _ => ⟨_, Eval.caseNil rfl (Eval.ret rfl), by simp⟩
  | nd :: t, hN, ok => by
    obtain ⟨okt, hM, hK⟩ := ok
    simp only [List.length_cons] at hN
    have hNt : t.length ≤ N := by omega
    obtain ⟨cr, hr, br⟩ := backward_spec hP N M TL F T A hF hT hA t hNt okt
    have hr' : Eval n o P (argsEnv [encF F, encKT T, encL A, encF t]) (P 220)
        (encVT (backwardL o F T A t)) cr := by
      rw [hP.backward]
      exact hr
    have hV := backward_small o F T A t hNt okt
    obtain ⟨ca, ha, ba⟩ := assoc_spec (n := n) (o := o) hP encLL nd.1 ([] : List (List ι)) T
    have ha' : Eval n o P (argsEnv [encKT T, Val.vtx nd.1, Val.nil]) (P 210)
        (encLL (assocL o nd.1 [] T)) ca := by
      rw [hP.assoc]
      exact ha
    obtain ⟨cw, hw, bw⟩ := rowsFor_spec (n := n) (o := o) hP N M F (backwardL o F T A t) A nd.1
      nd.2.2 hF hV hA (assocL o nd.1 [] T) hK
    have hw' : Eval n o P (argsEnv [encF F, encVT (backwardL o F T A t), encL A, Val.vtx nd.1,
        encL nd.2.2, encLL (assocL o nd.1 [] T)]) (P 219)
        (encRowsN (rowsForL o F (backwardL o F T A t) A nd.1 nd.2.2 (assocL o nd.1 [] T)))
        cw := by
      rw [hP.rowsFor]
      exact hw
    have ar : (t.length + 1) * (6 * TL + 15 + M * (10 * N + 46)) =
        t.length * (6 * TL + 15 + M * (10 * N + 46)) + (6 * TL + 15 + M * (10 * N + 46)) := by
      ring
    have ar2 : (nd.2.2.length + (t.map (fun nd => nd.2.2.length)).sum) * (2 * (M * sumC N M)) =
        nd.2.2.length * (2 * (M * sumC N M)) +
          (t.map (fun nd => nd.2.2.length)).sum * (2 * (M * sumC N M)) := by ring
    have m1 : (assocL o nd.1 [] T).length * (entC N M nd.2.2.length + 6) ≤
        M * (entC N M nd.2.2.length + 6) := Nat.mul_le_mul_right _ hM
    have m2 : M * (entC N M nd.2.2.length + 6) =
        nd.2.2.length * (2 * (M * sumC N M)) + M * (10 * N + 46) := by
      unfold entC
      ring
    refine ⟨_, Eval.caseCons (a := encNode nd) (b := encF t) rfl
      (Eval.letC (vals := [encF F, encKT T, encL A, encF t]) rfl hr'
        (Eval.letA (w := Val.vtx nd.1) rfl
          (Eval.letA (w := Val.pair (encL nd.2.1) (encL nd.2.2)) rfl
            (Eval.letA (w := encL nd.2.2) rfl
              (Eval.letA (w := Val.nil) rfl
                (Eval.letC (vals := [encKT T, Val.vtx nd.1, Val.nil]) rfl ha'
                  (Eval.letC (vals := [encF F, encVT (backwardL o F T A t), encL A,
                      Val.vtx nd.1, encL nd.2.2, encLL (assocL o nd.1 [] T)]) rfl hw'
                    (Eval.letA (w := Val.pair (Val.vtx nd.1)
                        (encRowsN (rowsForL o F (backwardL o F T A t) A nd.1 nd.2.2
                          (assocL o nd.1 [] T)))) rfl
                      (Eval.letA (w := encVT (backwardL o F T A (nd :: t))) rfl
                        (Eval.ret rfl)))))))))), ?_⟩
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Under `HasTables P` and `VSmall N M VT`, function 221 computes `answerL`, in at most
`|rs| (6 N + 12 M + 16) + 3` steps. -/
theorem answer_spec (hP : HasTables P) (N M : ℕ) (VT : List (ι × List (Row ι)))
    (hV : VSmall N M VT) : ∀ rs : List ι, ∃ c,
    Eval n o P (argsEnv [encVT VT, encL rs]) answerBody (Val.bool (answerL o VT rs)) c ∧
      c ≤ rs.length * (6 * N + 12 * M + 16) + 3
  | [] => ⟨_, Eval.caseNil rfl (Eval.letA (w := Val.bool true) rfl (Eval.ret rfl)), by simp⟩
  | r :: t => by
    obtain ⟨cr, hr, br⟩ := answer_spec hP N M VT hV t
    have hr' : Eval n o P (argsEnv [encVT VT, encL t]) (P 221) (Val.bool (answerL o VT t))
        cr := by
      rw [hP.answer]
      exact hr
    obtain ⟨cv, hv, bv⟩ := assoc_spec (n := n) (o := o) hP encRowsN r ([] : List (Row ι)) VT
    have hv' : Eval n o P (argsEnv [encVT VT, Val.vtx r, Val.nil]) (P 210)
        (encRowsN (assocL o r [] VT)) cv := by
      rw [hP.assoc]
      exact hv
    obtain ⟨cl, hl, bl⟩ := look_spec (n := n) (o := o) hP ([] : List ι) (assocL o r [] VT)
    have hl' : Eval n o P (argsEnv [Val.nil, encRowsN (assocL o r [] VT)]) (P 291)
        (encOpt (lookL o [] (assocL o r [] VT))) cl := by
      rw [hP.look]
      exact hl
    have ar : (t.length + 1) * (6 * N + 12 * M + 16) =
        t.length * (6 * N + 12 * M + 16) + (6 * N + 12 * M + 16) := by ring
    have rl := rows_len o hV r
    have vl := hV.1
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at bl
    have m1 : (assocL o r [] VT).length * 12 ≤ M * 12 := Nat.mul_le_mul_right _ rl
    cases hlk : lookL o [] (assocL o r [] VT) with
    | none =>
      have ev : answerL o VT (r :: t) = false := by
        simp only [answerL, hlk]
      rw [ev]
      rw [hlk] at hl'
      refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL t) rfl
        (Eval.letC (vals := [encVT VT, encL t]) rfl hr'
          (Eval.letA (w := Val.nil) rfl
            (Eval.letC (vals := [encVT VT, Val.vtx r, Val.nil]) rfl hv'
              (Eval.letC (vals := [Val.nil, encRowsN (assocL o r [] VT)]) rfl hl'
                (Eval.caseNil rfl (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl))))))), ?_⟩
      simp only [List.length_cons]
      omega
    | some x =>
      obtain ⟨s, f⟩ := x
      rw [hlk] at hl'
      cases f with
      | true =>
        have ev : answerL o VT (r :: t) = answerL o VT t := by
          simp only [answerL, hlk, Bool.true_and]
        rw [ev]
        refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL t) rfl
          (Eval.letC (vals := [encVT VT, encL t]) rfl hr'
            (Eval.letA (w := Val.nil) rfl
              (Eval.letC (vals := [encVT VT, Val.vtx r, Val.nil]) rfl hv'
                (Eval.letC (vals := [Val.nil, encRowsN (assocL o r [] VT)]) rfl hl'
                  (Eval.caseCons (a := encEnt (s, true)) (b := Val.nil) rfl
                    (Eval.letA (w := Val.bool true) rfl
                      (Eval.ifT rfl (Eval.ret rfl)))))))), ?_⟩
        simp only [List.length_cons]
        omega
      | false =>
        have ev : answerL o VT (r :: t) = false := by
          simp only [answerL, hlk, Bool.false_and]
        rw [ev]
        refine ⟨_, Eval.caseCons (a := Val.vtx r) (b := encL t) rfl
          (Eval.letC (vals := [encVT VT, encL t]) rfl hr'
            (Eval.letA (w := Val.nil) rfl
              (Eval.letC (vals := [encVT VT, Val.vtx r, Val.nil]) rfl hv'
                (Eval.letC (vals := [Val.nil, encRowsN (assocL o r [] VT)]) rfl hl'
                  (Eval.caseCons (a := encEnt (s, false)) (b := Val.nil) rfl
                    (Eval.letA (w := Val.bool false) rfl
                      (Eval.ifF rfl
                        (Eval.letA (w := Val.bool false) rfl (Eval.ret rfl))))))))), ?_⟩
        simp only [List.length_cons]
        omega

theorem forestL_len (o : Oracle ι) (U : List ι) : ∀ suf : List ι,
    (forestL o U suf).length = suf.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (forestL_len o U t)

/-- Function 290 computes `tablesL`: the forest, the two passes and the test at the roots. The
bound is the sum of the bounds of the parts. -/
theorem tables_spec (hP : HasTables P) (N M TL : ℕ) (U A ord : List ι) (hU : U.length ≤ N)
    (hO : ord.length ≤ N) (hA : A.length ≤ N) (hF : FSmall N (forestL o U ord))
    (fwd : FwdOK o N M TL (forestL o U ord) (forestL o U ord)
      (initL (lastsL (compsL o ord ord))))
    (hT : (forwardL o (forestL o U ord) (forestL o U ord)
      (initL (lastsL (compsL o ord ord)))).length ≤ TL)
    (back : BackOK o N M n (forestL o U ord)
      (forwardL o (forestL o U ord) (forestL o U ord) (initL (lastsL (compsL o ord ord)))) A
      (forestL o U ord)) : ∃ c,
    Eval n o P (argsEnv [encL U, encL A, encL ord]) tablesBody (Val.bool (tablesL o U A ord)) c ∧
      c ≤ ord.length * (nodeCost N + 5) + 41 * (N + 1) ^ 2 + 7 * ord.length +
        ord.length * (6 * TL + 13) +
        ((forestL o U ord).map (fun nd => nd.2.2.length)).sum * nodeKC N M +
        ord.length * (6 * TL + 15 + M * (10 * N + 46)) +
        ((forestL o U ord).map (fun nd => nd.2.2.length)).sum * (2 * (M * sumC N M)) +
        ord.length * (6 * N + 12 * M + 16) + 20 := by
  obtain ⟨c1, h1, b1⟩ := forest_spec (n := n) (o := o) hP.forest' N U hU ord hO
  have h1' : Eval n o P (argsEnv [encL U, encL ord]) (P 203) (encF (forestL o U ord)) c1 := by
    rw [hP.forest'.forest]
    exact h1
  obtain ⟨c2, h2, b2⟩ := roots_spec (n := n) (o := o) hP.forest' N ord hO
  have h2' : Eval n o P (argsEnv [encL ord]) (P 204) (encL (lastsL (compsL o ord ord))) c2 := by
    rw [hP.forest'.roots]
    exact h2
  obtain ⟨c3, h3, b3⟩ := init_spec (n := n) (o := o) hP (lastsL (compsL o ord ord))
  have h3' : Eval n o P (argsEnv [encL (lastsL (compsL o ord ord))]) (P 216)
      (encKT (initL (lastsL (compsL o ord ord)))) c3 := by
    rw [hP.init]
    exact h3
  obtain ⟨c4, h4, b4⟩ := forward_spec (n := n) (o := o) hP N M TL (forestL o U ord) hF
    (forestL o U ord) (initL (lastsL (compsL o ord ord))) fwd
  have h4' : Eval n o P (argsEnv [encF (forestL o U ord), encF (forestL o U ord),
      encKT (initL (lastsL (compsL o ord ord)))]) (P 215)
      (encKT (forwardL o (forestL o U ord) (forestL o U ord)
        (initL (lastsL (compsL o ord ord))))) c4 := by
    rw [hP.forward]
    exact h4
  have fl := forestL_len o U ord
  obtain ⟨c5, h5, b5⟩ := backward_spec (n := n) (o := o) hP N M TL (forestL o U ord)
    (forwardL o (forestL o U ord) (forestL o U ord) (initL (lastsL (compsL o ord ord)))) A
    hF hT hA (forestL o U ord) (by rw [fl]; exact hO) back
  have h5' : Eval n o P (argsEnv [encF (forestL o U ord),
      encKT (forwardL o (forestL o U ord) (forestL o U ord)
        (initL (lastsL (compsL o ord ord)))), encL A, encF (forestL o U ord)]) (P 220)
      (encVT (backwardL o (forestL o U ord)
        (forwardL o (forestL o U ord) (forestL o U ord) (initL (lastsL (compsL o ord ord)))) A
        (forestL o U ord))) c5 := by
    rw [hP.backward]
    exact h5
  have hV := backward_small o (forestL o U ord)
    (forwardL o (forestL o U ord) (forestL o U ord) (initL (lastsL (compsL o ord ord)))) A
    (forestL o U ord) (by rw [fl]; exact hO) back
  obtain ⟨c6, h6, b6⟩ := answer_spec (n := n) (o := o) hP N M _ hV (lastsL (compsL o ord ord))
  have h6' : Eval n o P (argsEnv [encVT (backwardL o (forestL o U ord)
      (forwardL o (forestL o U ord) (forestL o U ord) (initL (lastsL (compsL o ord ord)))) A
      (forestL o U ord)), encL (lastsL (compsL o ord ord))]) (P 221)
      (Val.bool (tablesL o U A ord)) c6 := by
    rw [hP.answer]
    exact h6
  refine ⟨_, Eval.letC (vals := [encL U, encL ord]) rfl h1'
    (Eval.letC (vals := [encL ord]) rfl h2'
      (Eval.letC (vals := [encL (lastsL (compsL o ord ord))]) rfl h3'
        (Eval.letC (vals := [encF (forestL o U ord), encF (forestL o U ord),
            encKT (initL (lastsL (compsL o ord ord)))]) rfl h4'
          (Eval.letC (vals := [encF (forestL o U ord),
              encKT (forwardL o (forestL o U ord) (forestL o U ord)
                (initL (lastsL (compsL o ord ord)))), encL A, encF (forestL o U ord)]) rfl h5'
            (Eval.letC (vals := [encVT (backwardL o (forestL o U ord)
                (forwardL o (forestL o U ord) (forestL o U ord)
                  (initL (lastsL (compsL o ord ord)))) A (forestL o U ord)),
                encL (lastsL (compsL o ord ord))]) rfl h6' (Eval.ret rfl)))))), ?_⟩
  obtain ⟨_, s2⟩ := compsL_size o ord ord
  have rl : (lastsL (compsL o ord ord)).length ≤ ord.length := by
    have k : ∀ Cs : List (List ι), (lastsL Cs).length ≤ Cs.length := by
      intro Cs
      induction Cs with
      | nil => exact Nat.le_refl _
      | cons C r ih =>
        show (lastL C ++ lastsL r).length ≤ r.length + 1
        rw [List.length_append]
        rcases lastL_cases C with e | ⟨a, e⟩
        · rw [e]
          simp only [List.length_nil]
          omega
        · rw [e]
          simp only [List.length_cons, List.length_nil]
          omega
    exact (k _).trans s2
  rw [fl] at b4 b5
  generalize 41 * (N + 1) ^ 2 = R at *
  have m6 : (lastsL (compsL o ord ord)).length * (6 * N + 12 * M + 16) ≤
      ord.length * (6 * N + 12 * M + 16) := Nat.mul_le_mul_right _ rl
  omega

end Generic

end EHFPaper.Lang
