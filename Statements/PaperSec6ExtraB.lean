import Statements.PaperS6bCentres
import Statements.PaperS6bTransB

/-!
# Further in-text assertions of Section 6.2 (outside proofs)

paper.tex 2887 and 3058-3060: if more than 16 closed neighborhoods are needed, five well
separated common neighbors can be selected, and there is a pyramid two of whose constituent
paths contain vertices of the segment.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Statement

/-- paper.tex 3058: `P`, `B` as in Sec. 6.2.2 in an even-hole-free graph `G[J]`,
`I = p s … p t` a segment. If no set of at most 16 vertices of `J` has a closed neighborhood
covering the common neighbors with a neighbor in `I`, there are five distinct, pairwise
nonadjacent such vertices whose subpaths are well separated: for `i < j` every neighbor of
`w i` on the path is at least two positions before every neighbor of `w j`. -/
def fiveSelected : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V) (s t : ℕ),
    EvenHoleFreeOn G J → PathAndSet G J p n B → s ≤ t → t ≤ n →
    (¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) →
      ∃ w : Fin 5 → V, Function.Injective w ∧
        (∀ i, w i ∈ commonNbrs G J p n B ∧ ∃ k, s ≤ k ∧ k ≤ t ∧ G.Adj (w i) (p k)) ∧
        (∀ i j, ¬ G.Adj (w i) (w j)) ∧
        ∀ i j, i < j → ∀ k ≤ n, ∀ l ≤ n, G.Adj (w i) (p k) → G.Adj (w j) (p l) → k + 1 < l

/-- paper.tex 2887 and 3060: under the hypotheses of lem:segment-separation there is a pyramid of `G[J]`
two of whose constituent paths contain a vertex of the segment `I = p s … p t`. The paper says
that the two outer constituent paths do; the statement only asserts two distinct ones. Only the
existence of the pyramid is stated; its construction from the three vertices of
lem:five-terminals is part of the proof (`x_pyr`). -/
def segmentPyramid : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : ℕ → V) (n : ℕ) (B : Finset V) (s t : ℕ),
    HubFree G J → EvenHoleFreeOn G J → PathAndSet G J p n B → s ≤ t → t ≤ n →
    (¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) →
      ∃ (a : V) (T : Pyramid G J a) (i j : Fin 3), i ≠ j ∧
        (∃ k, s ≤ k ∧ k ≤ t ∧ ∃ l ≤ (T.leg i).n, (T.leg i).p l = p k) ∧
        (∃ k, s ≤ k ∧ k ≤ t ∧ ∃ l ≤ (T.leg j).n, (T.leg j).p l = p k)

end Statement

section ExtraB

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A `Terminal` of OrderedGoal (4056) is a common neighbor of the path and `B`. -/
theorem x_common {J B : Finset V} {p : ℕ → V} {n : ℕ} {v : V}
    (tv : Terminal G J B p (n + 1) v) : v ∈ commonNbrs G J p n B := by
  obtain ⟨vj, nb, np, ⟨b, bb, badj⟩, ⟨k, _, kn, kadj⟩⟩ := tv
  show v ∈ rim G J (pathVertices p n) ∩ rim G J B
  refine Finset.mem_inter.mpr ⟨p1_mem_rim.mpr ⟨vj, ?_, p k,
    mem_pathPortion.mpr ⟨k, Nat.zero_le _, kn, rfl⟩, kadj⟩, p1_mem_rim.mpr ⟨vj, nb, b, bb, badj⟩⟩
  intro h
  obtain ⟨i, _, hi, eq⟩ := mem_pathPortion.mp h
  exact np i hi eq

/-- The hypothesis "no 16 closed neighborhoods cover" in the form of OrderedGoal. -/
theorem x_noCover {J B : Finset V} {p : ℕ → V} {n s t : ℕ}
    (no : ¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) :
    ¬ SegmentCover G J B p (n + 1) s (t + 1) 16 := by
  rintro ⟨C, cj, cc, dom⟩
  apply no
  refine ⟨C, cj, cc, ?_⟩
  rintro v hv ⟨i, si, it, adj⟩
  have tv := p1_terminal hv
  obtain ⟨c, hc, h⟩ := dom v tv ⟨i, si, by omega, adj.symm⟩
  by_cases vc : v ∈ C
  · exact p1_mem_closed.mpr (Or.inl vc)
  · refine p1_mem_closed.mpr (Or.inr (p1_mem_rim.mpr ⟨tv.1, vc, c, hc, ?_⟩))
    rcases h with e | e
    · exact False.elim (vc (by rw [e]; exact hc))
    · exact e

/-- paper.tex 2887 and 3058 for an even-hole-free graph, from `five_terminals`
(OrderedGoal 5056). -/
theorem x_five (ehf : EvenHoleFree G) {J B : Finset V} {p : ℕ → V} {n s t : ℕ}
    (pas : PathAndSet G J p n B) (st : s ≤ t) (tn : t ≤ n)
    (no : ¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) :
    ∃ w : Fin 5 → V, Function.Injective w ∧
      (∀ i, w i ∈ commonNbrs G J p n B ∧ ∃ k, s ≤ k ∧ k ≤ t ∧ G.Adj (w i) (p k)) ∧
      (∀ i j, ¬ G.Adj (w i) (w j)) ∧
      ∀ i j, i < j → ∀ k ≤ n, ∀ l ≤ n, G.Adj (w i) (p k) → G.Adj (w j) (p l) → k + 1 < l := by
  have off := p1_off pas
  have noCover := x_noCover G no
  obtain ⟨path, bj, conn, offB⟩ := pas
  obtain ⟨w, term, gap⟩ := five_terminals G ehf path conn off noCover
  refine ⟨fun i => w i.val, ?_, ?_, ?_, ?_⟩
  · intro i j e
    by_contra ne
    have vne : i.val ≠ j.val := fun h => ne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne vne with h | h
    · exact (gap i.val j.val h j.isLt).1 e
    · exact (gap j.val i.val h i.isLt).1 e.symm
  · intro i
    obtain ⟨tv, k, sk, kt, kadj⟩ := term i.val i.isLt
    exact ⟨x_common G tv, k, sk, by omega, kadj.symm⟩
  · intro i j
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact (gap i.val j.val h j.isLt).2.1
    · have e : i = j := Fin.ext h
      rw [e]
      exact fun adj => adj.ne rfl
    · exact fun adj => (gap j.val i.val h i.isLt).2.1 adj.symm
  · intro i j ij k hk l hl e1 e2
    have lt : i.val < j.val := ij
    exact (gap i.val j.val lt j.isLt).2.2 k l (by omega) (by omega) e1.symm e2.symm

/-- paper.tex 3060 for a hub-free vertex set of an even-hole-free graph: the pyramid of
`bridge_shape` (OrderedGoal 8161) for the three vertices of `three_from_segment` (OrderedGoal 5993). -/
theorem x_pyr (ehf : EvenHoleFree G) {J B : Finset V} {p : ℕ → V} {n s t : ℕ}
    (free : HubFree G J) (pas : PathAndSet G J p n B) (st : s ≤ t) (tn : t ≤ n)
    (no : ¬ ∃ Z, Z ⊆ J ∧ Z.card ≤ 16 ∧ ∀ v ∈ commonNbrs G J p n B,
        (∃ i, s ≤ i ∧ i ≤ t ∧ G.Adj v (p i)) → v ∈ closedSetNbhdIn G J Z) :
    ∃ (a : V) (T : Pyramid G J a) (i j : Fin 3), i ≠ j ∧
      (∃ k, s ≤ k ∧ k ≤ t ∧ ∃ l ≤ (T.leg i).n, (T.leg i).p l = p k) ∧
      (∃ k, s ≤ k ∧ k ≤ t ∧ ∃ l ≤ (T.leg j).n, (T.leg j).p l = p k) := by
  have off := p1_off pas
  have noCover := x_noCover G no
  obtain ⟨path, bj, conn, offB⟩ := pas
  obtain ⟨x, y, z, tx, ty, tz, xs, _, zs, xy, yz, xz, tri⟩ :=
    three_from_segment G ehf path conn off noCover
  obtain ⟨a, u, ex⟩ := terminal_ends G tx
  obtain ⟨v, b, ez⟩ := terminal_ends G tz
  have vn := lt_of_le_of_lt ez.ord ez.bound
  have uv := ends_gap G (before_of_spaced G xz) ex ez
  obtain ⟨i₀, si, it, ix⟩ := xs
  obtain ⟨j₀, _, jt, jz⟩ := zs
  have su : s ≤ u := si.trans (ex.limits i₀ (by omega) ix.symm).2
  have vt : v < t + 1 := lt_of_le_of_lt (ez.limits j₀ (by omega) jz.symm).1 jt
  obtain ⟨D, Q, f, m, i, j, db, hostQ, bridge, fy, tail, sideQ⟩ :=
    return_side G tx ty tz off xy yz xz tri
  have strictlyInside (h : ℕ) (hm : h ≤ m) (k : ℕ) (hk : k ≤ Q.n)
      (edge : G.Adj (Q.p k) (f h)) : 0 < k ∧ k < Q.n := by
    have adj := edge.symm
    rw [sideQ.clean h hm k hk adj] at adj
    obtain ⟨lo, hi⟩ := sideQ.ends.limits k (by omega) adj
    exact ⟨lt_of_lt_of_le sideQ.left lo, lt_of_le_of_lt hi sideQ.right⟩
  have missX : ∀ h ≤ m, ¬ G.Adj x (f h) := by
    intro h hm edge
    rw [← Q.first] at edge
    exact (Nat.lt_irrefl 0) (strictlyInside h hm 0 (Nat.zero_le _) edge).1
  have missZ : ∀ h ≤ m, ¬ G.Adj z (f h) := by
    intro h hm edge
    rw [← Q.last] at edge
    exact (Nat.lt_irrefl _) (strictlyInside h hm Q.n le_rfl edge).2
  obtain ⟨P, l, r, hostP, first, last, gapL, gapR, sideP⟩ :=
    first_side G path off tx ty tz xy yz xz ex ez fy tail missX missZ
  have apart : Far G (pathPortion p u (v+1)) D := by
    intro c hc d hd
    obtain ⟨k, _, kv, rfl⟩ := mem_pathPortion.mp hc
    obtain ⟨ne, miss⟩ := ((mem_offPath G).mp (off (db hd))).2 k (by omega)
    exact ⟨Ne.symm ne, miss⟩
  have h : RimBridge G J P Q f m l r i j :=
    ⟨apart, hostP, hostQ, bridge, sideP, sideQ⟩
  obtain ⟨c, T, _, _, i', j', ne, hu, hv⟩ :=
    bridge_shape G J x z _ D P Q f m l r i j h gapL gapR
      (bridge_type G ehf h (noSplitTriple_of_hubFree free))
  have hu' : P.p 1 ∈ pathPortion (T.leg i').p 1 ((T.leg i').n + 1) := hu
  have hv' : P.p (P.n - 1) ∈ pathPortion (T.leg j').p 1 ((T.leg j').n + 1) := hv
  obtain ⟨k, _, hk, eq⟩ := mem_pathPortion.mp hu'
  obtain ⟨k', _, hk', eq'⟩ := mem_pathPortion.mp hv'
  exact ⟨c, T, i', j', ne,
    ⟨u, su, by omega, k, by omega, eq.symm.trans first⟩,
    ⟨v, by omega, by omega, k', by omega, eq'.symm.trans last⟩⟩

end ExtraB

/-- paper.tex 2887 and 3058. -/
theorem fiveSelected_holds : Statement.fiveSelected := by
  intro V _ _ G _ J p n B s t free ps st tn nocover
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
  obtain ⟨w, inj, mem, nonadj, spaced⟩ :=
    x_five (restrictTo G J) (evenHoleFree_restrictTo free) ps' st tn nocover'
  have wj : ∀ i, w i ∈ J := fun i => t1_commonNbrs_sub (restrictTo G J) (mem i).1
  refine ⟨w, inj, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hc, k, sk, kt, e⟩ := mem i
    have hc' : w i ∈ commonNbrs G J p n B := by
      rw [← eC]
      exact hc
    exact ⟨hc', k, sk, kt, (ag _ (wj i) _ (pj k (le_trans kt tn))).mp e⟩
  · intro i j e
    exact nonadj i j ((ag _ (wj i) _ (wj j)).mpr e)
  · intro i j ij k hk l hl e1 e2
    exact spaced i j ij k hk l hl ((ag _ (wj i) _ (pj k hk)).mpr e1)
      ((ag _ (wj j) _ (pj l hl)).mpr e2)

/-- paper.tex 3060. -/
theorem segmentPyramid_holds : Statement.segmentPyramid := by
  intro V _ _ G _ J p n B s t hub free ps st tn nocover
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
  obtain ⟨a, T, i, j, ne, hi, hj⟩ :=
    x_pyr (restrictTo G J) (evenHoleFree_restrictTo free) (agree_hubFree ag.symm hub)
      ps' st tn nocover'
  exact ⟨a, t1_pyramid ag T, i, j, ne, hi, hj⟩

end EHFPaper
