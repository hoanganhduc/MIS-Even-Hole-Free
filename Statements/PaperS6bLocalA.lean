import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal

/-!
# Section 6.3, first part: lem:localhit, lem:endpointcover, lem:atomintercept, the family `𝒵`

Proofs of `Global.localhit`, `Global.endpointcover`, `Global.atomintercept` (the statements of
`PaperSec6` with the whole graph even-hole-free) from `OrderedGoal` and `PaperBridge`, and of
`Statement.inZFamilyIff`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section LocalA

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Membership in `N_J(a)`. -/
theorem p2a_mem_nbhdIn {J : Finset V} {a v : V} : v ∈ nbhdIn G J a ↔ v ∈ J ∧ G.Adj a v := by
  unfold nbhdIn
  rw [Finset.mem_inter, mem_nbhd G]

/-- The paper's `D = J - N[a]` is `remaining G J {a}` of OrderedGoal. -/
theorem p2a_outside_eq (J : Finset V) (a : V) : outsideIn G J a = remaining G J {a} := by
  ext z
  rw [mem_remaining G, Finset.mem_inter, mem_exterior G]
  constructor
  · rintro ⟨zj, ne, na⟩
    refine ⟨zj, ?_⟩
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact ⟨ne, na⟩
  · rintro ⟨zj, h⟩
    exact ⟨zj, h a (Finset.mem_singleton_self _)⟩

end LocalA

/-- lem:localhit, paper.tex 3256-3259, with the whole graph even-hole-free: from `LocalHits`
(OrderedGoal 3727) under hub-freeness. -/
theorem localhit_global : Global.localhit := by
  intro V _ _ G _ J a ehf hyp F bram ne meet
  obtain ⟨free, _, aj⟩ := hyp
  have near : ∀ X, F X → ∃ z ∈ X, G.Adj a z := by
    intro X fx
    obtain ⟨z, hz⟩ := meet X fx
    obtain ⟨zx, zn⟩ := Finset.mem_inter.mp hz
    exact ⟨z, zx, (p2a_mem_nbhdIn.mp zn).2⟩
  obtain ⟨W, wj, Q, qj, sw, sq, qa, hits⟩ :=
    localHits_of_hubFree ehf free J (Finset.Subset.refl J) a aj F bram ne near
  exact ⟨W, Q, wj, fun z hz => p2a_mem_nbhdIn.mpr ⟨qj hz, qa z hz⟩, hits, sw, sq⟩

/-- lem:endpointcover, paper.tex 3286-3288, with the whole graph even-hole-free: from
`endpoint_cover` (OrderedGoal 16101) for the relation "the pair belongs to `R`". -/
theorem endpointcover_global : Global.endpointcover := by
  intro V _ _ G _ J a ehf hyp Y R ysub dom five
  have five' : ¬ ∃ S, S ⊆ R ∧ S.card = 5 ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ¬ ConflictPair G e f := five
  have bound : NoFivePairs G (fun x y => (x, y) ∈ R) := by
    intro s y pairs stable ends
    apply five'
    have inj : Function.Injective (fun i : Fin 5 => (s i, y i)) := by
      intro i j eq
      by_contra ne
      exact (stable i j ne).1 (congrArg Prod.fst eq)
    refine ⟨Finset.univ.image (fun i : Fin 5 => (s i, y i)), ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact pairs i
    · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    · intro e he f hf ne conf
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
      have ij : i ≠ j := by
        intro eq
        apply ne
        rw [eq]
      have conf' : (s i = s j ∨ G.Adj (s i) (s j)) ∨ (y i = y j ∨ G.Adj (y i) (y j)) := conf
      rcases conf' with (eq | adj) | (eq | adj)
      · exact (stable i j ij).1 eq
      · exact (stable i j ij).2 adj
      · exact (ends i j ij).1 eq
      · exact (ends i j ij).2 adj
  have domain : ∀ x y, (fun x y => (x, y) ∈ R) x y → x ∈ nbhdIn G J a ∧ y ∈ Y :=
    fun x y h => dom (x, y) h
  obtain ⟨U, ux, Z, zy, su, sz, cover⟩ := endpoint_cover ehf bound domain
  exact ⟨U, Z, ux, zy, su, sz, fun e he => cover e.1 e.2 he⟩

/-- lem:atomintercept, paper.tex 3356-3358, with the whole graph even-hole-free. The proof is
that of `intercept_of_four` (OrderedGoal 16203) with the location `W ⊆ X ∪ A` kept. -/
theorem atomintercept_global : Global.atomintercept := by
  intro V _ _ G _ J a ehf hyp A asub atom comp
  obtain ⟨free, _, aj⟩ := hyp
  have deq : outsideIn G J a = remaining G J {a} := p2a_outside_eq J a
  have sub : A ⊆ remaining G J {a} := by
    rw [← deq]
    exact asub
  have sides : BagSides G J A a := by
    intro U usub conn
    obtain ⟨x, hx⟩ := conn.1
    have usub' : U ⊆ outsideIn G J a \ A := by
      rw [deq]
      exact usub
    have part : Piece G (outsideIn G J a \ A) (region G (outsideIn G J a \ A) x) :=
      region_piece G (usub' hx)
    have uc : U ⊆ region G (outsideIn G J a \ A) x := joined_region G conn usub' hx
    have cl : IsComplete G (rim G J (region G (outsideIn G J a \ A) x) ∩ A) := comp _ part
    have conv : ∀ w, w ∈ A ∩ setNbhd G U →
        w ∈ rim G J (region G (outsideIn G J a \ A) x) ∩ A := by
      intro w hw
      obtain ⟨wa, wn⟩ := Finset.mem_inter.mp hw
      obtain ⟨_, z, zu, edge⟩ := (mem_setNbhd G).mp wn
      refine Finset.mem_inter.mpr ⟨?_, wa⟩
      show w ∈ J ∩ setNbhd G (region G (outsideIn G J a \ A) x)
      refine Finset.mem_inter.mpr ⟨((mem_remaining G).mp (sub wa)).1,
        (mem_setNbhd G).mpr ⟨?_, z, uc zu, edge⟩⟩
      intro wc
      exact (Finset.mem_sdiff.mp (region_sub G _ x wc)).2 wa
    intro u hu v hv ne
    exact cl u (conv u hu) v (conv v hv) ne
  have bound : NoFivePairs G (EndRel G J A a) :=
    four_ends ehf (noSplitTriple_of_hubFree free) (noLoading_of_hubFree free) aj sub
      ((isAtom_iff_atom (G := G) A).mp atom) sides
  have domain : ∀ x y, EndRel G J A a x y → x ∈ nbhdIn G J a ∧ y ∈ A :=
    fun x y h => ⟨p2a_mem_nbhdIn.mpr ⟨h.1, h.2.1⟩, h.2.2.1⟩
  obtain ⟨U, ux, Z, za, small, small', cover⟩ := endpoint_cover ehf bound domain
  refine ⟨U ∪ Z, Finset.union_subset_union ux za, ?_, ?_⟩
  · exact (alpha_cover G (Finset.Subset.refl (U ∪ Z))).trans (Nat.add_le_add small small')
  · intro T tj conn near meets
    obtain ⟨x0, hx0⟩ := near
    obtain ⟨y0, hy0⟩ := meets
    have near' : ∃ x ∈ T, G.Adj a x :=
      ⟨x0, (Finset.mem_inter.mp hx0).1, (p2a_mem_nbhdIn.mp (Finset.mem_inter.mp hx0).2).2⟩
    have meets' : ∃ y ∈ T, y ∈ A :=
      ⟨y0, (Finset.mem_inter.mp hy0).1, (Finset.mem_inter.mp hy0).2⟩
    obtain ⟨x, hx, y, hy, pair⟩ := end_pair_in_set sub tj conn near' meets'
    rcases cover x y pair with xu | yz
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_union_left _ xu⟩⟩
    · exact ⟨y, Finset.mem_inter.mpr ⟨hy, Finset.mem_union_right _ yz⟩⟩

/-- paper.tex 3511-3513: the equivalent form of `Z ∈ 𝒵` and nonemptiness of `𝓕_Z`. No
hypothesis on the graph is used. -/
theorem inZFamilyIff_holds : Statement.inZFamilyIff := by
  intro V _ _ G _ J a hyp F bram ne meet Z zsub
  have key : InZFamily G J a F Z ↔
      ∀ Q, Q ⊆ nbhdIn G J a → alpha G Q ≤ 2 → ∃ M, F M ∧ Disjoint M (Z ∪ Q) := by
    constructor
    · intro inz Q qx small
      obtain ⟨_, h⟩ := inz
      by_contra no
      apply h Q qx small
      intro P hP
      have hP' : ∃ T, F T ∧ Disjoint T Z ∧ P = T ∩ nbhdIn G J a := hP
      obtain ⟨T, ft, dz, eq⟩ := hP'
      by_contra none
      apply no
      refine ⟨T, ft, Finset.disjoint_union_right.mpr ⟨dz, Finset.disjoint_left.mpr ?_⟩⟩
      intro v vT vQ
      apply none
      refine ⟨v, ?_, vQ⟩
      rw [eq]
      exact Finset.mem_inter.mpr ⟨vT, qx vQ⟩
    · intro h
      refine ⟨zsub, ?_⟩
      intro Q qx small hits
      obtain ⟨M, fm, dis⟩ := h Q qx small
      obtain ⟨dz, dq⟩ := Finset.disjoint_union_right.mp dis
      have pr : Projected F (nbhdIn G J a) Z (M ∩ nbhdIn G J a) := by
        unfold Projected
        exact ⟨M, fm, dz, rfl⟩
      obtain ⟨v, vP, vQ⟩ := hits (M ∩ nbhdIn G J a) pr
      exact Finset.disjoint_left.mp dq (Finset.mem_inter.mp vP).1 vQ
  refine ⟨key, ?_⟩
  intro inz
  have small : alpha G (∅ : Finset V) ≤ 2 := by
    apply alpha_le G
    intro I sub _
    rw [Finset.subset_empty.mp sub]
    simp
  obtain ⟨M, fm, dis⟩ := key.mp inz ∅ (Finset.empty_subset _) small
  have pr : Projected F (nbhdIn G J a) Z (M ∩ nbhdIn G J a) := by
    unfold Projected
    exact ⟨M, fm, (Finset.disjoint_union_right.mp dis).1, rfl⟩
  exact ⟨M ∩ nbhdIn G J a, pr⟩

end EHFPaper
