import Statements.PaperSec6Bridged
import Statements.PaperSec6Local

/-!
# Further in-text assertions of Section 6 (outside proofs)

Statements and proofs for sentences of Section 6 of `paper.tex` that are not part of a numbered
statement: the centre added to the set `Q` of lem:localhit (516, 3253), the property of the
chosen ordering (2131-2133, 2482), the end of an initial segment that is an arm (2510), and the
monotonicity of the trace family (3518).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section ExtraDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- paper.tex 2131-2133: the rule that chooses the ordering `x, y, z` for lem:route-naming. Either
the ordering has an `xy`-path in `W` with no neighbor of `z` and `z`-arms at two distinct edges;
or no ordering has such a path, and some `xy`-path in `W` with no neighbor of `z` carries a
`z`-arm (as the orderings given by a long constituent path in lem:route-pyramid do). -/
def IsChosenOrdering (H : Finset V) (a x y z : V) : Prop :=
  DoubleOrdering G H a x y z ∨
    ((∀ x' y' z', IsNeighborOrdering G H a x' y' z' → ¬ DoubleOrdering G H a x' y' z') ∧
      ∃ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n ∧
        ∃ (f : ℕ → V) (m : ℕ), IsArmOn G (routeW H a z) z P.p P.n f m)

end ExtraDefs

namespace Statement

/-- paper.tex 516 and 3253: for `Q ⊆ N_J(a)` with `α(Q) ≤ 2`, the set `Q ∪ {a}` has independence
number at most two; and if `W ∪ Q` meets every member of a family that avoids `a` and meets
`N_J(a)`, then `W ∪ Q ∪ {a}` meets every member that contains `a` or meets `N_J(a)`. -/
def localhitCenter : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (a : V) (Q : Finset V), Q ⊆ nbhdIn G J a → alpha G Q ≤ 2 →
      alpha G (insert a Q) ≤ 2 ∧
      ∀ (F : Finset V → Prop) (W : Finset V),
        (∀ M, F M → a ∉ M → (M ∩ nbhdIn G J a).Nonempty → ∃ v ∈ M, v ∈ W ∪ Q) →
        ∀ M, F M → (a ∈ M ∨ (M ∩ nbhdIn G J a).Nonempty) → ∃ v ∈ M, v ∈ W ∪ insert a Q

/-- paper.tex 2131-2133 and 2482: under the hypotheses of lem:route-naming the choice rule can be
followed, and for every ordering it allows, no `xy`-path in `W` contains a neighbor of `z`. -/
def chosenOrdering : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a : V), NamingHyp G H a →
      (∃ x y z, IsNeighborOrdering G H a x y z ∧ IsChosenOrdering G H a x y z) ∧
      ∀ x y z, IsNeighborOrdering G H a x y z → IsChosenOrdering G H a x y z →
        ∀ P : Route G (routeW H a z) x y, ¬ SeesPath G z P.p P.n

/-- paper.tex 2510: an initial segment `f 0, …, f t` of a path that is a `z`-arm on the path `p`
ends at the first vertex of the path with a neighbor on `p`: `f t` has a neighbor on `p` and no
earlier vertex has one. -/
def armSegmentEnd : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (z : V) (p : ℕ → V) (n k : ℕ) (f : ℕ → V) (t : ℕ),
    IsArmAt G W z p n k f t →
      (∃ i ≤ n, G.Adj (f t) (p i)) ∧ ∀ j < t, ∀ i ≤ n, ¬ G.Adj (f j) (p i)

/-- paper.tex 3518: for `Z' ⊆ Z` every member of `𝓕_Z` is a member of `𝓕_{Z'}`: the trace
`B ∩ X` of a member disjoint from the deleted set does not depend on that set. -/
def traceFamilyMono : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → Prop) (X Z Z' : Finset V),
    Z' ⊆ Z → ∀ P, traceFamily F X Z P → traceFamily F X Z' P

end Statement

/-- paper.tex 516 and 3253. -/
theorem localhitCenter_holds : Statement.localhitCenter := by
  intro V _ _ G _ J a Q sub small
  have mem : ∀ u ∈ Q, G.Adj a u := fun u hu => (enc_mem_nbhdIn.mp (sub hu)).2
  refine ⟨alpha_le G ?_, ?_⟩
  · intro I hI ind
    by_cases ha : a ∈ I
    · have one : I ⊆ {a} := by
        intro u hu
        rcases Finset.mem_insert.mp (hI hu) with e | hq
        · exact Finset.mem_singleton.mpr e
        · exact False.elim (ind a ha u hu (mem u hq))
      have card := Finset.card_le_card one
      rw [Finset.card_singleton] at card
      omega
    · have inQ : I ⊆ Q := by
        intro u hu
        rcases Finset.mem_insert.mp (hI hu) with e | hq
        · exact False.elim (ha (e ▸ hu))
        · exact hq
      exact (card_le_alpha G inQ ind).trans small
  · intro F W hit M fm cases
    by_cases ha : a ∈ M
    · exact ⟨a, ha, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    · obtain ⟨v, vm, hv⟩ := hit M fm ha (cases.resolve_left ha)
      refine ⟨v, vm, ?_⟩
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h)

theorem extra_fin3_cover : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
    ∀ k : Fin 3, k = i ∨ k = j ∨ k = l := by decide

theorem extra_fin3_all : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

theorem extra_fin3_set {V : Type*} [DecidableEq V] (q : Fin 3 → V) (i j l : Fin 3)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    ({q 0, q 1, q 2} : Finset V) = {q i, q j, q l} := by
  have c := extra_fin3_cover i j l ij il jl
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · rcases c 0 with e | e | e <;> rw [e] at h <;>
        first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    · rcases c 1 with e | e | e <;> rw [e] at h <;>
        first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    · rcases c 2 with e | e | e <;> rw [e] at h <;>
        first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · rcases extra_fin3_all i with e | e | e <;> rw [e] at h <;>
        first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    · rcases extra_fin3_all j with e | e | e <;> rw [e] at h <;>
        first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
    · rcases extra_fin3_all l with e | e | e <;> rw [e] at h <;>
        first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)

/-- The ordering given by a long constituent path of the pyramid of lem:route-pyramid. -/
theorem extra_chosen_of_leg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : Finset V} {a : V} (T : Pyramid G H a)
    (hset : nbhdIn G H a = {(T.leg 0).p 0, (T.leg 1).p 0, (T.leg 2).p 0})
    (arms : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → 0 < (T.leg l).n →
      ∃ P : Route G (routeW H a ((T.leg l).p 0)) ((T.leg i).p 0) ((T.leg j).p 0),
        ¬ SeesPath G ((T.leg l).p 0) P.p P.n ∧
        IsArmOn G (routeW H a ((T.leg l).p 0)) ((T.leg l).p 0) P.p P.n
          (fun k => (T.leg l).p (k + 1)) ((T.leg l).n - 1))
    (noDbl : ∀ x' y' z', IsNeighborOrdering G H a x' y' z' → ¬ DoubleOrdering G H a x' y' z')
    (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (long : 0 < (T.leg l).n) :
    ∃ x y z, IsNeighborOrdering G H a x y z ∧ IsChosenOrdering G H a x y z := by
  obtain ⟨P, miss, arm⟩ := arms i j l ij il jl long
  refine ⟨(T.leg i).p 0, (T.leg j).p 0, (T.leg l).p 0, ⟨?_, ?_, ?_, ?_⟩,
    Or.inr ⟨noDbl, P, miss, _, _, arm⟩⟩
  · exact hset.trans (extra_fin3_set (fun k => (T.leg k).p 0) i j l ij il jl)
  · exact (T.paired i j ij 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
  · exact (T.paired i l il 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
  · exact (T.paired j l jl 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1

/-- paper.tex 2131-2133 and 2482, from lem:route-pyramid, lem:route-pair and lem:route-uniform. -/
theorem chosenOrdering_holds : Statement.chosenOrdering := by
  intro V _ _ G _ H a hyp
  constructor
  · by_cases ex : ∃ x y z, IsNeighborOrdering G H a x y z ∧ DoubleOrdering G H a x y z
    · obtain ⟨x, y, z, ord, dbl⟩ := ex
      exact ⟨x, y, z, ord, Or.inl dbl⟩
    · have noDbl : ∀ x' y' z', IsNeighborOrdering G H a x' y' z' →
          ¬ DoubleOrdering G H a x' y' z' :=
        fun x' y' z' ord dbl => ex ⟨x', y', z', ord, dbl⟩
      obtain ⟨T, hset, arms⟩ := routePyramid_holds G H a hyp
      rcases T.long 0 1 (by decide) with long | long
      · exact extra_chosen_of_leg G T hset arms noDbl 1 2 0 (by decide) (by decide) (by decide)
          long
      · exact extra_chosen_of_leg G T hset arms noDbl 0 2 1 (by decide) (by decide) (by decide)
          long
  · intro x y z ord chosen
    rcases chosen with dbl | ⟨noDbl, P₀, miss₀, _⟩
    · obtain ⟨P₀, miss₀, two⟩ := dbl
      have pair := routePair_holds G H a x y z hyp ord
      exact pair.1 (pair.2 P₀ miss₀ two)
    · exact routeUniform_holds G H a hyp noDbl x y z ord ⟨P₀, miss₀⟩

/-- paper.tex 2510. -/
theorem armSegmentEnd_holds : Statement.armSegmentEnd := by
  intro V _ _ G _ W z p n k f t arm
  obtain ⟨kn, _, _, contacts⟩ := arm
  refine ⟨⟨k, by omega, (contacts t le_rfl k (by omega)).mpr ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
  intro j jt i hi adj
  have h := (contacts j (by omega) i hi).mp adj
  omega

/-- paper.tex 3518. -/
theorem traceFamilyMono_holds : Statement.traceFamilyMono := by
  intro V _ _ F X Z Z' sub P member
  obtain ⟨T, ft, dis, eq⟩ := member
  exact ⟨T, ft, Finset.disjoint_of_subset_right sub dis, eq⟩

end EHFPaper
