import Statements.PaperAlgoFacts
import Statements.PaperOrder
import Statements.PaperSmallFacts

/-!
# Facts about the ordering procedure and the forest

Proofs of `Statement.freshBound`, `Statement.subtreeDescendants` and `Statement.archive`.
They use the invariant lemmas of `PaperOrder` and the forest lemmas of `PaperSmallFacts`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace EHFPaper

namespace AlgoFacts

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Queue

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The invariant of the list of pairs: the first entries partition some set `S` into pairwise
disjoint, pairwise anticomplete sets (`Parts`), and every pair satisfies `LiveBlock`. -/
def QueueGood (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (q : List (Finset V × Finset V)) : Prop :=
  (∃ S, Parts G (q.map Prod.fst) S) ∧ ∀ e ∈ q, LiveBlock G U e.1 e.2

theorem queueGood_step (ehf : EvenHoleFree G) {U : Finset V} (centers : CenterHits G U)
    (loc : LocalHits G U) {q q' : List (Finset V × Finset V)} {v : V}
    (good : QueueGood G U q) (step : OrderStep G U q v q') : QueueGood G U q' := by
  obtain ⟨⟨S, parts⟩, valid⟩ := good
  cases step with
  | @keep C T rest meet =>
    change Parts G (C :: rest.map Prod.fst) S at parts
    obtain ⟨vc, vt⟩ := Finset.mem_inter.mp ((C ∩ T).min'_mem meet)
    cases parts with
    | @cons _ X _ dis anti restp =>
      obtain ⟨cut, newValid⟩ := next_state (valid (C, T) List.mem_cons_self) vc vt dis anti
        restp (fun e h => valid e (List.mem_cons_of_mem _ h))
      exact ⟨⟨_, cut⟩, newValid⟩
  | @fresh C T T' rest miss found meet =>
    change Parts G (C :: rest.map Prod.fst) S at parts
    have live := valid (C, T) List.mem_cons_self
    have gone : ¬ (C ∩ T).Nonempty := by
      rw [miss]
      exact Finset.not_nonempty_empty
    obtain ⟨T0, found0, _, _, liveT⟩ := fresh_block ehf centers loc live gone
    have e : T0 = T' := Option.some.inj (found0.symm.trans found)
    rw [e] at liveT
    obtain ⟨vc, vt⟩ := Finset.mem_inter.mp ((C ∩ T').min'_mem meet)
    cases parts with
    | @cons _ X _ dis anti restp =>
      obtain ⟨cut, newValid⟩ := next_state liveT vc vt dis anti
        restp (fun e h => valid e (List.mem_cons_of_mem _ h))
      exact ⟨⟨_, cut⟩, newValid⟩

theorem queueGood_reachable (ehf : EvenHoleFree G) {U : Finset V} (centers : CenterHits G U)
    (loc : LocalHits G U) {q : List (Finset V × Finset V)} (reach : QueueReachable G U q) :
    QueueGood G U q := by
  induction reach with
  | refl =>
    obtain ⟨parts, pieces⟩ := scanPieces_spec G U
    refine ⟨⟨U, ?_⟩, ?_⟩
    · rw [queue_domains]
      exact parts
    · intro e he
      obtain ⟨C, hc, rfl⟩ := List.mem_map.mp he
      exact live_root G (pieces C hc)
  | tail _ step ih =>
    obtain ⟨v, st⟩ := step
    exact queueGood_step ehf centers loc ih st

end Queue

end AlgoFacts

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance AlgoFacts

/-- paper.tex 496, 961, 1558. -/
theorem freshBound_holds : Statement.freshBound := by
  intro V _ _ G _ ehf U free q reach
  obtain ⟨⟨S, parts⟩, valid⟩ := queueGood_reachable ehf (centerHits_of_hubFree ehf free)
    (localHits_of_hubFree ehf free) reach
  refine ⟨?_, ?_, ?_⟩
  · intro C T rest eq miss
    have live : LiveBlock G U C T := valid (C, T) (by rw [eq]; exact List.mem_cons_self)
    have gone : ¬ (C ∩ T).Nonempty := by
      rw [miss]
      exact Finset.not_nonempty_empty
    exact live_exhausted G live gone
  · intro e he
    exact live_bound (valid e he)
  · intro e he e' he'
    rw [Finset.disjoint_left]
    intro t tr te'
    obtain ⟨_, tnot, z, zC, edge⟩ := mem_rim_iff.mp tr
    have m1 : e.1 ∈ q.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
    have m2 : e'.1 ∈ q.map Prod.fst := List.mem_map.mpr ⟨e', he', rfl⟩
    obtain ⟨_, closed⟩ := parts_closed parts m1
    obtain ⟨sub', _⟩ := parts_closed parts m2
    exact tnot (closed z zC t (sub' te') edge)

/-- paper.tex 538. -/
theorem subtreeDescendants_holds : Statement.subtreeDescendants := by
  intro V _ _ G _ U ord ok v hv u
  constructor
  · have main : ∀ n : ℕ, ∀ w ∈ U, (subtreeSet G ord w).card = n → ∀ x ∈ subtreeSet G ord w,
        Relation.ReflTransGen (fun a b => b ∈ children G ord a) w x := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih w hw cn x hx
      by_cases same : x = w
      · subst same
        exact Relation.ReflTransGen.refl
      · obtain ⟨c, child, xc, _⟩ := exists_child ok hw (Finset.mem_erase.mpr ⟨same, hx⟩)
        obtain ⟨cD, cne, _⟩ := child_spec ok hw child
        have cU : c ∈ U := subtree_sub ok hw cD
        have less : (subtreeSet G ord c).card < n := by
          rw [← cn]
          apply Finset.card_lt_card
          exact ⟨subtree_nest ok hw cD,
            fun h => subtree_not_mem ok hw cD cne (h (subtree_self ok hw))⟩
        exact Relation.ReflTransGen.head child (ih _ less c cU rfl x xc)
    exact main _ v hv rfl u
  · intro reach
    induction reach with
    | refl => exact subtree_self ok hv
    | tail _ step ih =>
      have aU := subtree_sub ok hv ih
      exact subtree_nest ok hv ih (child_spec ok aU step).1

/-- Eq. (11), paper.tex 1858-1861. -/
theorem archive_holds : Statement.archive :=
  archive_of order_holds subtreeComponent_holds

end EHFPaper
