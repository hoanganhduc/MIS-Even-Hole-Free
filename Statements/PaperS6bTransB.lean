import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal
import Statements.PaperS6bAgree
import Statements.PaperS6bRes

/-!
# From the whole-graph form to the induced-subgraph form: Sections 6.2 and 6.3

Each `<name>_transfer` derives `Statement.<name>` (which assumes that `G[J]` is even-hole-free)
from `Global.<name>` (which also assumes that the whole graph is even-hole-free), by applying the
latter to `restrictTo G J`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Tools

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem t1_ag (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :
    AgreeOn (restrictTo G J) G J :=
  fun _ hu _ hv => restrictTo_adj_of_mem hu hv

variable {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- A constituent path of a pyramid, in a graph with the same edges inside the set. -/
def t1_leg {S : Finset V} {a : V} (ag : AgreeOn G₁ G₂ S) (ha : a ∈ S) (X : Leg G₁ S a) :
    Leg G₂ S a :=
  { p := X.p,
    n := X.n,
    path := agree_onPath ag X.path,
    avoids := X.avoids,
    apex := fun i hi =>
      (ag a ha _ (X.path.1 i (Nat.lt_succ_of_le hi))).symm.trans (X.apex i hi) }

/-- A pyramid in a graph with the same edges inside the set; same vertices. -/
def t1_pyramid {S : Finset V} {a : V} (ag : AgreeOn G₁ G₂ S) (T : Pyramid G₁ S a) :
    Pyramid G₂ S a :=
  { apex := T.apex,
    leg := fun i => t1_leg ag T.apex (T.leg i),
    paired := fun i j ij k hk l hl => ⟨(T.paired i j ij k hk l hl).1,
      (ag _ ((T.leg i).path.1 k (Nat.lt_succ_of_le hk)) _
        ((T.leg j).path.1 l (Nat.lt_succ_of_le hl))).symm.trans (T.paired i j ij k hk l hl).2⟩,
    long := T.long }

theorem t1_pathAndSet {J : Finset V} (ag : AgreeOn G₁ G₂ J) {p : ℕ → V} {n : ℕ}
    {B : Finset V} (h : PathAndSet G₁ J p n B) : PathAndSet G₂ J p n B := by
  obtain ⟨path, bj, conn, off⟩ := h
  exact ⟨agree_onPath ag path, bj, agree_joined (ag.mono bj) conn,
    fun b hb i hi => ⟨(off b hb i hi).1,
      fun e => (off b hb i hi).2 ((ag b (bj hb) _ (path.1 i (Nat.lt_succ_of_le hi))).mpr e)⟩⟩

theorem t1_commonNbrs {J : Finset V} (ag : AgreeOn G₁ G₂ J) {p : ℕ → V} {n : ℕ}
    {B : Finset V} (h : PathAndSet G₁ J p n B) :
    commonNbrs G₁ J p n B = commonNbrs G₂ J p n B := by
  obtain ⟨path, bj, conn, off⟩ := h
  have pj : pathVertices p n ⊆ J := by
    intro u hu
    obtain ⟨j, _, hj, eq⟩ := mem_pathPortion.mp hu
    rw [eq]
    exact path.1 j hj
  unfold commonNbrs
  rw [agree_rimSet ag (Finset.Subset.refl J) pj, agree_rimSet ag (Finset.Subset.refl J) bj]

theorem t1_commonNbrs_sub (G : SimpleGraph V) [DecidableRel G.Adj] {J : Finset V}
    {p : ℕ → V} {n : ℕ} {B : Finset V} {v : V} (hv : v ∈ commonNbrs G J p n B) : v ∈ J := by
  unfold commonNbrs at hv
  have h1 : v ∈ rim G J (pathVertices p n) := (Finset.mem_inter.mp hv).1
  unfold rim at h1
  exact (Finset.mem_inter.mp h1).1

theorem t1_before {J : Finset V} (ag : AgreeOn G₁ G₂ J) {p : ℕ → V} {n : ℕ}
    (pj : ∀ i ≤ n, p i ∈ J) {s t : V} (hs : s ∈ J) (ht : t ∈ J)
    (h : SubpathBefore G₁ p n s t) : SubpathBefore G₂ p n s t :=
  fun i hi j hj e1 e2 =>
    h i hi j hj ((ag s hs _ (pj i hi)).mpr e1) ((ag t ht _ (pj j hj)).mpr e2)

/-- For two graphs with the same edges inside `J`, every edge of `H_Z` for `G₁` is an edge of
`H_Z` for `G₂`; the other direction is this lemma for `AgreeOn.symm`. -/
theorem t1_support_adj {J : Finset V} {a : V} {Z : Finset V} (ag : AgreeOn G₁ G₂ J)
    (ha : a ∈ J) {x y : V} (h : (supportGraph G₁ J a Z).Adj x y) :
    (supportGraph G₂ J a Z).Adj x y := by
  have eN : nbhdIn G₁ J a = nbhdIn G₂ J a := agree_nbhdIn ag (Finset.Subset.refl J) ha
  have eD : outsideIn G₁ J a = outsideIn G₂ J a := agree_outsideIn ag (Finset.Subset.refl J) ha
  have dJ : outsideIn G₂ J a ⊆ J := outsideIn_subset G₂ J a
  have key : ∀ u v,
      (u ∈ nbhdIn G₁ J a ∧ v ∈ nbhdIn G₁ J a ∧
        (G₁.Adj u v ∨ ∃ C, Piece G₁ (outsideIn G₁ J a \ Z) C ∧ u ∈ rim G₁ J C ∧
          v ∈ rim G₁ J C)) →
      (u ∈ nbhdIn G₂ J a ∧ v ∈ nbhdIn G₂ J a ∧
        (G₂.Adj u v ∨ ∃ C, Piece G₂ (outsideIn G₂ J a \ Z) C ∧ u ∈ rim G₂ J C ∧
          v ∈ rim G₂ J C)) := by
    rintro u v ⟨hu, hv, rest⟩
    rw [eN] at hu hv
    refine ⟨hu, hv, ?_⟩
    rcases rest with e | ⟨C, piece, cu, cv⟩
    · exact Or.inl ((ag u (nbhdIn_subset G₂ J a hu) v (nbhdIn_subset G₂ J a hv)).mp e)
    · rw [eD] at piece
      have cJ : C ⊆ J := fun w hw => dJ (Finset.mem_sdiff.mp (piece.1 hw)).1
      rw [agree_rimSet ag (Finset.Subset.refl J) cJ] at cu cv
      exact Or.inr ⟨C, agree_piece (ag.mono (Finset.sdiff_subset.trans dJ)) piece, cu, cv⟩
  obtain ⟨ne, h'⟩ := (SimpleGraph.fromRel_adj _ x y).mp h
  exact (SimpleGraph.fromRel_adj _ x y).mpr ⟨ne, h'.imp (key x y) (key y x)⟩

theorem t1_support_agree {J : Finset V} {a : V} (Z : Finset V) (ag : AgreeOn G₁ G₂ J)
    (ha : a ∈ J) (S : Finset V) :
    AgreeOn (supportGraph G₁ J a Z) (supportGraph G₂ J a Z) S :=
  fun _ _ _ _ => ⟨t1_support_adj ag ha, t1_support_adj ag.symm ha⟩

theorem t1_inZ {J : Finset V} {a : V} {F : Finset V → Prop} {Z : Finset V}
    (ag : AgreeOn G₁ G₂ J) (ha : a ∈ J) (h : InZFamily G₁ J a F Z) :
    InZFamily G₂ J a F Z := by
  have eN : nbhdIn G₁ J a = nbhdIn G₂ J a := agree_nbhdIn ag (Finset.Subset.refl J) ha
  have eD : outsideIn G₁ J a = outsideIn G₂ J a := agree_outsideIn ag (Finset.Subset.refl J) ha
  obtain ⟨zD, no⟩ := h
  rw [eD] at zD
  rw [eN] at no
  refine ⟨zD, ?_⟩
  intro Q qN aq
  have qJ : Q ⊆ J := qN.trans (nbhdIn_subset G₂ J a)
  exact no Q qN (by rw [agree_alpha (ag.mono qJ)]; exact aq)

end Tools

/-! ## Section 6.2 -/

theorem centres_transfer : Global.centres → Statement.centres := by
  intro glob V _ _ G _ J hub free F br
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  obtain ⟨Z, zj, card, hits⟩ := glob (restrictTo G J) J (evenHoleFree_restrictTo free)
    (agree_hubFree ag.symm hub) (agree_ehfOn ag.symm free) F (agree_bramble ag.symm br)
  refine ⟨Z, zj, card, ?_⟩
  rw [← agree_closedSetNbhdIn ag (Finset.Subset.refl J) zj]
  exact hits

theorem pyramidSeparation_transfer :
    Global.pyramidSeparation → Statement.pyramidSeparation := by
  intro glob V _ _ G _ J a hub free T
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  obtain ⟨l, pos, sep⟩ := glob (restrictTo G J) J a (evenHoleFree_restrictTo free)
    (agree_hubFree ag.symm hub) (agree_ehfOn ag.symm free) (t1_pyramid ag.symm T)
  refine ⟨l, pos, ?_⟩
  intro C piece i j ij
  have bj : (T.leg l).p (T.leg l).n ∈ J := (T.leg l).path.1 _ (Nat.lt_succ_self _)
  have e1 : closedNbhdIn (restrictTo G J) J a = closedNbhdIn G J a :=
    agree_closedNbhdIn ag (Finset.Subset.refl J) T.apex
  have e2 : closedNbhdIn (restrictTo G J) J ((T.leg l).p (T.leg l).n) =
      closedNbhdIn G J ((T.leg l).p (T.leg l).n) :=
    agree_closedNbhdIn ag (Finset.Subset.refl J) bj
  have piece' : Piece (restrictTo G J)
      (J \ (closedNbhdIn (restrictTo G J) J a ∪
        closedNbhdIn (restrictTo G J) J ((T.leg l).p (T.leg l).n))) C := by
    rw [e1, e2]
    exact agree_piece (ag.symm.mono Finset.sdiff_subset) piece
  exact sep C piece' i j ij

theorem fiveTerminals_transfer : Global.fiveTerminals → Statement.fiveTerminals := by
  intro glob V _ _ G _ J p n B hub free ps w inj mem nonadj order
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have ps' : PathAndSet (restrictTo G J) J p n B := t1_pathAndSet ag.symm ps
  have eC : commonNbrs (restrictTo G J) J p n B = commonNbrs G J p n B := t1_commonNbrs ag ps'
  have wj : ∀ i, w i ∈ J := fun i => t1_commonNbrs_sub G (mem i)
  have pj : ∀ i ≤ n, p i ∈ J := fun i hi => ps.1.1 i (Nat.lt_succ_of_le hi)
  have mem' : ∀ i, w i ∈ commonNbrs (restrictTo G J) J p n B := by
    intro i
    rw [eC]
    exact mem i
  obtain ⟨i, j, l, B', sub, conn, b1, b2, ex, u1, u2⟩ :=
    glob (restrictTo G J) J p n B (evenHoleFree_restrictTo free)
      (agree_hubFree ag.symm hub) (agree_ehfOn ag.symm free) ps' w inj mem'
      (fun i j e => nonadj i j ((ag (w i) (wj i) (w j) (wj j)).mp e))
      (fun i j ij => (order i j ij).imp (t1_before ag.symm pj (wj i) (wj j))
        (t1_before ag.symm pj (wj j) (wj i)))
  have bj : B' ⊆ J := sub.trans ps.2.1
  refine ⟨i, j, l, B', sub, agree_joined (ag.mono bj) conn, t1_before ag pj (wj i) (wj j) b1,
    t1_before ag pj (wj j) (wj l) b2, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := ex
    exact ⟨b, hb, (ag _ (wj j) b (bj hb)).mp e⟩
  · exact (existsUnique_congr
      (fun b => and_congr_right (fun hb => ag (w i) (wj i) b (bj hb)))).mp u1
  · exact (existsUnique_congr
      (fun b => and_congr_right (fun hb => ag (w l) (wj l) b (bj hb)))).mp u2

theorem segmentSeparation_transfer :
    Global.segmentSeparation → Statement.segmentSeparation := by
  intro glob V _ _ G _ J p n B s t hub free ps st tn nocover
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have ps' : PathAndSet (restrictTo G J) J p n B := t1_pathAndSet ag.symm ps
  have eC : commonNbrs (restrictTo G J) J p n B = commonNbrs G J p n B := t1_commonNbrs ag ps'
  have pj : ∀ i ≤ n, p i ∈ J := fun i hi => ps.1.1 i (Nat.lt_succ_of_le hi)
  have nocover' : ¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs (restrictTo G J) J p n B,
      (∃ i, s ≤ i ∧ i ≤ t ∧ (restrictTo G J).Adj v (p i)) →
        v ∈ closedSetNbhdIn (restrictTo G J) J Z := by
    rintro ⟨Z, zj, zc, cov⟩
    refine nocover ⟨Z, zj, zc, ?_⟩
    rintro v hv ⟨i, si, it, e⟩
    have hv' : v ∈ commonNbrs (restrictTo G J) J p n B := by
      rw [eC]
      exact hv
    have vj : v ∈ J := t1_commonNbrs_sub G hv
    have inN := cov v hv' ⟨i, si, it, (ag v vj _ (pj i (le_trans it tn))).mpr e⟩
    rw [agree_closedSetNbhdIn ag (Finset.Subset.refl J) zj] at inN
    exact inN
  obtain ⟨Y, yj, card, sep⟩ := glob (restrictTo G J) J p n B s t (evenHoleFree_restrictTo free)
    (agree_hubFree ag.symm hub) (agree_ehfOn ag.symm free) ps' st tn nocover'
  refine ⟨Y, yj, card, ?_⟩
  intro C piece
  have eY : closedSetNbhdIn (restrictTo G J) J Y = closedSetNbhdIn G J Y :=
    agree_closedSetNbhdIn ag (Finset.Subset.refl J) yj
  have piece' : Piece (restrictTo G J) (J \ closedSetNbhdIn (restrictTo G J) J Y) C := by
    rw [eY]
    exact agree_piece (ag.symm.mono Finset.sdiff_subset) piece
  have cj : C ⊆ J := fun u hu => (Finset.mem_sdiff.mp (piece.1 hu)).1
  have eCl : closedSetNbhdIn (restrictTo G J) J C = closedSetNbhdIn G J C :=
    agree_closedSetNbhdIn ag (Finset.Subset.refl J) cj
  have out := sep C piece'
  rw [eCl] at out
  exact out

/-! ## Section 6.3 -/

theorem localhit_transfer : Global.localhit → Statement.localhit := by
  intro glob V _ _ G _ J a hyp F br ne meets
  obtain ⟨hub, free, ha⟩ := hyp
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have eN : nbhdIn (restrictTo G J) J a = nbhdIn G J a :=
    agree_nbhdIn ag (Finset.Subset.refl J) ha
  have hyp' : LocalHyp (restrictTo G J) J a :=
    ⟨agree_hubFree ag.symm hub, agree_ehfOn ag.symm free, ha⟩
  have meets' : ∀ M, F M → (M ∩ nbhdIn (restrictTo G J) J a).Nonempty := by
    intro M fm
    rw [eN]
    exact meets M fm
  obtain ⟨W, Q, wj, qn, hits, aw, aq⟩ := glob (restrictTo G J) J a
    (evenHoleFree_restrictTo free) hyp' F
    (agree_bramble (ag.symm.mono (Finset.erase_subset a J)) br) ne meets'
  have qn' : Q ⊆ nbhdIn G J a := by
    rw [← eN]
    exact qn
  have qJ : Q ⊆ J := qn'.trans (nbhdIn_subset G J a)
  refine ⟨W, Q, wj, qn', hits, ?_, ?_⟩
  · rw [← agree_alpha (ag.mono wj)]
    exact aw
  · rw [← agree_alpha (ag.mono qJ)]
    exact aq

theorem endpointcover_transfer : Global.endpointcover → Statement.endpointcover := by
  intro glob V _ _ G _ J a hyp Y R yj mem nofive
  obtain ⟨hub, free, ha⟩ := hyp
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have eN : nbhdIn (restrictTo G J) J a = nbhdIn G J a :=
    agree_nbhdIn ag (Finset.Subset.refl J) ha
  have hyp' : LocalHyp (restrictTo G J) J a :=
    ⟨agree_hubFree ag.symm hub, agree_ehfOn ag.symm free, ha⟩
  have yJ : Y ⊆ J := fun u hu => (Finset.mem_sdiff.mp (yj hu)).1
  have nofive' : NoFiveNonconflicting (restrictTo G J) R := by
    rintro ⟨S, sr, card, non⟩
    refine nofive ⟨S, sr, card, ?_⟩
    intro e he f hf ne conf
    refine non e he f hf ne ?_
    have e1 : e.1 ∈ J := nbhdIn_subset G J a (mem e (sr he)).1
    have e2 : e.2 ∈ J := yJ (mem e (sr he)).2
    have f1 : f.1 ∈ J := nbhdIn_subset G J a (mem f (sr hf)).1
    have f2 : f.2 ∈ J := yJ (mem f (sr hf)).2
    rcases conf with (h | h) | (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ((ag _ e1 _ f1).mpr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((ag _ e2 _ f2).mpr h))
  have yj' : Y ⊆ J \ nbhdIn (restrictTo G J) J a := by
    rw [eN]
    exact yj
  have mem' : ∀ e ∈ R, e.1 ∈ nbhdIn (restrictTo G J) J a ∧ e.2 ∈ Y := by
    rw [eN]
    exact mem
  obtain ⟨UX, UY, ux, uy, ax, ay, cov⟩ := glob (restrictTo G J) J a
    (evenHoleFree_restrictTo free) hyp' Y R yj' mem' nofive'
  have ux' : UX ⊆ nbhdIn G J a := by
    rw [← eN]
    exact ux
  have uxJ : UX ⊆ J := ux'.trans (nbhdIn_subset G J a)
  refine ⟨UX, UY, ux', uy, ?_, ?_, cov⟩
  · rw [← agree_alpha (ag.mono uxJ)]
    exact ax
  · rw [← agree_alpha (ag.mono (uy.trans yJ))]
    exact ay

theorem atomintercept_transfer : Global.atomintercept → Statement.atomintercept := by
  intro glob V _ _ G _ J a hyp A aD atom clique
  obtain ⟨hub, free, ha⟩ := hyp
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have eN : nbhdIn (restrictTo G J) J a = nbhdIn G J a :=
    agree_nbhdIn ag (Finset.Subset.refl J) ha
  have eD : outsideIn (restrictTo G J) J a = outsideIn G J a :=
    agree_outsideIn ag (Finset.Subset.refl J) ha
  have hyp' : LocalHyp (restrictTo G J) J a :=
    ⟨agree_hubFree ag.symm hub, agree_ehfOn ag.symm free, ha⟩
  have dJ : outsideIn G J a ⊆ J := outsideIn_subset G J a
  have aJ : A ⊆ J := aD.trans dJ
  have aD' : A ⊆ outsideIn (restrictTo G J) J a := by
    rw [eD]
    exact aD
  have clique' : ∀ C, Piece (restrictTo G J) (outsideIn (restrictTo G J) J a \ A) C →
      IsComplete (restrictTo G J) (rim (restrictTo G J) J C ∩ A) := by
    intro C piece
    rw [eD] at piece
    have cJ : C ⊆ J := fun u hu => dJ (Finset.mem_sdiff.mp (piece.1 hu)).1
    have sJ : outsideIn G J a \ A ⊆ J := Finset.sdiff_subset.trans dJ
    have iJ : rim G J C ∩ A ⊆ J := Finset.inter_subset_right.trans aJ
    rw [agree_rimSet ag (Finset.Subset.refl J) cJ]
    exact agree_isComplete (ag.symm.mono iJ) (clique C (agree_piece (ag.mono sJ) piece))
  obtain ⟨W, wsub, aw, meets⟩ := glob (restrictTo G J) J a (evenHoleFree_restrictTo free)
    hyp' A aD' (agree_isAtom (ag.symm.mono aJ) atom) clique'
  have wsub' : W ⊆ nbhdIn G J a ∪ A := by
    rw [← eN]
    exact wsub
  have wJ : W ⊆ J := wsub'.trans (Finset.union_subset (nbhdIn_subset G J a) aJ)
  refine ⟨W, wsub', ?_, ?_⟩
  · rw [← agree_alpha (ag.mono wJ)]
    exact aw
  · intro S sj conn mx ma
    have sJ : S ⊆ J := sj.trans (Finset.erase_subset a J)
    have mx' : (S ∩ nbhdIn (restrictTo G J) J a).Nonempty := by
      rw [eN]
      exact mx
    exact meets S sj (agree_joined (ag.symm.mono sJ) conn) mx' ma

theorem localsupport_transfer : Global.localsupport → Statement.localsupport := by
  intro glob V _ _ G _ J a hyp Z zD
  obtain ⟨hub, free, ha⟩ := hyp
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have eN : nbhdIn (restrictTo G J) J a = nbhdIn G J a :=
    agree_nbhdIn ag (Finset.Subset.refl J) ha
  have eD : outsideIn (restrictTo G J) J a = outsideIn G J a :=
    agree_outsideIn ag (Finset.Subset.refl J) ha
  have hyp' : LocalHyp (restrictTo G J) J a :=
    ⟨agree_hubFree ag.symm hub, agree_ehfOn ag.symm free, ha⟩
  have dJ : outsideIn G J a ⊆ J := outsideIn_subset G J a
  have sJ : outsideIn G J a \ Z ⊆ J := Finset.sdiff_subset.trans dJ
  have agS : ∀ S : Finset V,
      AgreeOn (supportGraph (restrictTo G J) J a Z) (supportGraph G J a Z) S :=
    fun S => t1_support_agree Z ag ha S
  have zD' : Z ⊆ outsideIn (restrictTo G J) J a := by
    rw [eD]
    exact zD
  obtain ⟨chordal, supp⟩ := glob (restrictTo G J) J a (evenHoleFree_restrictTo free) hyp' Z zD'
  rw [eN] at chordal supp
  rw [eD] at supp
  refine ⟨fun p n r => chordal p n (agree_rim (agS _).symm r), ?_⟩
  intro M mN complete three
  have mJ : M ⊆ J := mN.trans (nbhdIn_subset G J a)
  have three' : 3 ≤ alpha (restrictTo G J) M := by
    rw [agree_alpha (ag.mono mJ)]
    exact three
  obtain ⟨C, piece, all⟩ := supp M mN (agree_isComplete (agS M).symm complete) three'
  have cJ : C ⊆ J := fun w hw => sJ (piece.1 hw)
  refine ⟨C, agree_piece (ag.mono sJ) piece, ?_⟩
  intro I iM card ind
  obtain ⟨inRim, uniq⟩ := all I iM card (agree_independent (ag.symm.mono (iM.trans mJ)) ind)
  rw [agree_rimSet ag (Finset.Subset.refl J) cJ] at inRim
  refine ⟨inRim, ?_⟩
  intro C' piece' sub'
  have cJ' : C' ⊆ J := fun w hw => sJ (piece'.1 hw)
  have sub'' : I ⊆ rim (restrictTo G J) J C' := by
    rw [agree_rimSet ag (Finset.Subset.refl J) cJ']
    exact sub'
  exact uniq C' (agree_piece (ag.symm.mono sJ) piece') sub''

theorem traceBramble_transfer : Global.traceBramble → Statement.traceBramble := by
  intro glob V _ _ G _ J a hyp F br ne meets Z zD
  obtain ⟨hub, free, ha⟩ := hyp
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have eN : nbhdIn (restrictTo G J) J a = nbhdIn G J a :=
    agree_nbhdIn ag (Finset.Subset.refl J) ha
  have eD : outsideIn (restrictTo G J) J a = outsideIn G J a :=
    agree_outsideIn ag (Finset.Subset.refl J) ha
  have hyp' : LocalHyp (restrictTo G J) J a :=
    ⟨agree_hubFree ag.symm hub, agree_ehfOn ag.symm free, ha⟩
  have agS : ∀ S : Finset V,
      AgreeOn (supportGraph (restrictTo G J) J a Z) (supportGraph G J a Z) S :=
    fun S => t1_support_agree Z ag ha S
  have meets' : ∀ M, F M → (M ∩ nbhdIn (restrictTo G J) J a).Nonempty := by
    intro M fm
    rw [eN]
    exact meets M fm
  have zD' : Z ⊆ outsideIn (restrictTo G J) J a := by
    rw [eD]
    exact zD
  obtain ⟨trace, bram⟩ := glob (restrictTo G J) J a (evenHoleFree_restrictTo free) hyp' F
    (agree_bramble (ag.symm.mono (Finset.erase_subset a J)) br) ne meets' Z zD'
  rw [eN] at trace bram
  constructor
  · intro S sj conn dis mx
    have sJ : S ⊆ J := sj.trans (Finset.erase_subset a J)
    exact agree_joined (agS _) (trace S sj (agree_joined (ag.symm.mono sJ) conn) dis mx)
  · exact agree_bramble (agS _) bram

theorem localnesting_transfer : Global.localnesting → Statement.localnesting := by
  intro glob V _ _ G _ J a hyp F br ne meets
  obtain ⟨hub, free, ha⟩ := hyp
  have ag : AgreeOn (restrictTo G J) G J := t1_ag G J
  have eN : nbhdIn (restrictTo G J) J a = nbhdIn G J a :=
    agree_nbhdIn ag (Finset.Subset.refl J) ha
  have eD : outsideIn (restrictTo G J) J a = outsideIn G J a :=
    agree_outsideIn ag (Finset.Subset.refl J) ha
  have hyp' : LocalHyp (restrictTo G J) J a :=
    ⟨agree_hubFree ag.symm hub, agree_ehfOn ag.symm free, ha⟩
  have dJ : outsideIn G J a ⊆ J := outsideIn_subset G J a
  have meets' : ∀ M, F M → (M ∩ nbhdIn (restrictTo G J) J a).Nonempty := by
    intro M fm
    rw [eN]
    exact meets M fm
  obtain ⟨C, comp, nest⟩ := glob (restrictTo G J) J a (evenHoleFree_restrictTo free) hyp' F
    (agree_bramble (ag.symm.mono (Finset.erase_subset a J)) br) ne meets'
  refine ⟨C, ?_, ?_⟩
  · intro Z hz
    have piece := comp Z (t1_inZ ag.symm ha hz)
    rw [eD] at piece
    exact agree_piece (ag.mono (Finset.sdiff_subset.trans dJ)) piece
  · intro Z Z' hz hz' sub
    exact nest Z Z' (t1_inZ ag.symm ha hz) (t1_inZ ag.symm ha hz') sub

end EHFPaper
