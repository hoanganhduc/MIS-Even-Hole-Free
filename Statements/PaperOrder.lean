import Statements.PaperStatements
import Statements.PaperSec6
import Statements.PaperBridge

/-!
# Lemmas 4.8-4.9 and Theorem 4.10 in the form of the paper

The literal procedures of `PaperDefs` (`cliqueFamily`, `search`, `chooseBlock`, `OrderRun`) are
analysed directly, with the bramble inputs obtained from hub-freeness in `PaperBridge`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## The family of cliques in an even-hole-free graph -/

section Family

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sec. 3.2: in an even-hole-free graph every member of `𝒞(J)` is a clique of `J`. -/
theorem cliqueFamily_valid (ehf : EvenHoleFree G) (J : Finset V) :
    ∀ L ∈ cliqueFamily G J, L ⊆ J ∧ IsComplete G L := by
  intro L hL
  rw [cliqueFamily_eq_cliquePool_of_ehf ehf J] at hL
  have h := cliquePool_valid G _ L hL
  rw [Finset.sort_toFinset] at h
  exact h

/-- Sec. 3.2: in an even-hole-free graph every clique of `J` lies in a member of `𝒞(J)`. -/
theorem cliqueFamily_covers (ehf : EvenHoleFree G) (J : Finset V) :
    ∀ A ⊆ J, IsComplete G A → ∃ L ∈ cliqueFamily G J, A ⊆ L := by
  intro A sub cl
  rw [cliqueFamily_eq_cliquePool_of_ehf ehf J]
  have inc : A ⊆ (J.sort (· ≤ ·)).toFinset := by
    rw [Finset.sort_toFinset]
    exact sub
  exact cliquePool_covers ehf (J.sort (· ≤ ·)) A inc cl

/-- The union of a family of cliques has independence number at most the size of the family
(copy of the private lemma `small_union`, OrderedGoal 24620). -/
theorem alpha_biUnion_le (T : Finset (Finset V)) (cl : ∀ L ∈ T, IsComplete G L) :
    alpha G (T.biUnion id) ≤ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.card_empty]
    apply alpha_le G
    intro I sub _
    simpa using Finset.card_le_card sub
  | @insert L T fresh ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem fresh]
    have one := alpha_of_complete (cl L (Finset.mem_insert_self L T))
    have rest := ih (fun A h => cl A (Finset.mem_insert_of_mem h))
    have bound := alpha_cover G (Finset.Subset.refl (L ∪ T.biUnion id))
    change alpha G (L ∪ T.biUnion id) ≤ _
    omega

/-- Lemma 4.9, paper.tex 1530-1531: a subset of `J` that hits the family of heavy sets satisfies
Eq. (3). -/
theorem balanced_of_hits {J B Z : Finset V} {k : ℕ} (zj : Z ⊆ J)
    (hit : Hits (Heavy G J B k) Z) : BalancedFor G k J B Z := by
  refine ⟨zj, fun R piece => ?_⟩
  rw [Finset.inter_comm]
  exact balance_of_hits G hit R piece.2.1 piece.1

/-- Lemma 4.9, paper.tex 1530-1531: a set that satisfies Eq. (3) hits the family of heavy sets. -/
theorem hits_of_balanced {J B Z : Finset V} {k : ℕ} (bal : BalancedFor G k J B Z) :
    Hits (Heavy G J B k) Z := by
  intro X hx
  by_contra miss
  have sub : X ⊆ J \ Z := fun z hz =>
    Finset.mem_sdiff.mpr ⟨hx.1 hz, fun zs => miss ⟨z, hz, zs⟩⟩
  obtain ⟨x, h⟩ := hx.2.1.1
  have inc : X ⊆ region G (J \ Z) x := joined_region G hx.2.1 sub h
  have bound := bal.2 _ (region_piece G (sub h))
  have part : X ∩ B ⊆ B ∩ region G (J \ Z) x := by
    intro z hz
    obtain ⟨zx, zb⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨zb, inc zx⟩
  have mono := EHFExchange.alpha_mono G part
  have big := hx.2.2
  omega

end Family

/-! ## Lemma 4.8 and Lemma 4.9 -/

section Search

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma 4.9 with the two bramble inputs as hypotheses: the search of Sec. 3.2 (candidates:
unions of exactly `min(K, |𝒞(J)|)` members; test: Eq. (3); choice: least list of labels)
returns a union of at most `K` members of `𝒞(J)` that satisfies Eq. (3) and has independence
number at most `K`. -/
theorem search_spec (ehf : EvenHoleFree G) {U J : Finset V} (centers : CenterHits G U)
    (loc : LocalHits G U) (ju : J ⊆ U) (B : Finset V) (bound : alpha G B ≤ 2 * 10074 + 1) :
    ∃ Z, search G J B = some Z ∧ IsCliqueUnion G J paperK Z ∧
      IsBalancedSeparator G J B Z ∧ alpha G Z ≤ 10074 := by
  classical
  obtain ⟨T, tp, ct, hit⟩ :=
    pool_hits ehf centers loc ju (cliqueFamily_covers ehf J) (heavy_bramble G bound)
  have size : T.card ≤ min paperK (cliqueFamily G J).card := le_min ct (Finset.card_le_card tp)
  obtain ⟨R, tr, rp, eq⟩ := Finset.exists_subsuperset_card_eq tp size (min_le_right _ _)
  have good : Hits (Heavy G J B 10074) (R.biUnion id) := by
    intro X hx
    obtain ⟨v, h, found⟩ := hit X hx
    obtain ⟨L, hL, member⟩ := Finset.mem_biUnion.mp found
    exact ⟨v, h, Finset.mem_biUnion.mpr ⟨L, tr hL, member⟩⟩
  have inside : R.biUnion id ⊆ J := by
    intro v hv
    obtain ⟨L, hL, member⟩ := Finset.mem_biUnion.mp hv
    exact (cliqueFamily_valid ehf J L (rp hL)).1 member
  have cand : R.biUnion id ∈ searchCandidates G J := by
    unfold searchCandidates
    exact Finset.mem_image.mpr ⟨R, Finset.mem_powersetCard.mpr ⟨rp, eq⟩, rfl⟩
  have balR : IsBalancedSeparator G J B (R.biUnion id) := balanced_of_hits inside good
  have pass : (R.biUnion id).sort (· ≤ ·) ∈ searchPassing G J B := by
    unfold searchPassing
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨cand, balR⟩, rfl⟩
  have ne : (searchPassing G J B).Nonempty := ⟨_, pass⟩
  obtain ⟨ys, hys, eqys⟩ :
      ∃ ys, ys ∈ searchPassing G J B ∧ search G J B = some ys.toFinset :=
    ⟨_, (searchPassing G J B).min'_mem ne, by unfold search; exact dif_pos ne⟩
  unfold searchPassing at hys
  obtain ⟨Z, hz, zy⟩ := Finset.mem_image.mp hys
  obtain ⟨zc, bal⟩ := Finset.mem_filter.mp hz
  unfold searchCandidates at zc
  obtain ⟨T', ht, tz⟩ := Finset.mem_image.mp zc
  obtain ⟨sub', card'⟩ := Finset.mem_powersetCard.mp ht
  have back : ys.toFinset = Z := by
    rw [← zy]
    exact Finset.sort_toFinset _ _
  rw [back] at eqys
  have small : T'.card ≤ 10074 := by
    rw [card']
    exact min_le_left _ _
  have union : Z = T'.biUnion id := tz.symm
  refine ⟨Z, eqys, ⟨T', sub', small, union⟩, bal, ?_⟩
  rw [union]
  exact (alpha_biUnion_le T' (fun L h => (cliqueFamily_valid ehf J L (sub' h)).2)).trans small

/-- Lemma 4.8 (lem:globalhit), paper.tex 1503-1505. -/
theorem globalHit_holds : Statement.globalHit := by
  unfold Statement.globalHit
  intro V _ _ G _ ehf J free F family
  obtain ⟨T, tp, ct, hit⟩ := pool_hits_of_hubFree ehf free (Finset.Subset.refl J)
    (cliqueFamily_covers ehf J) family
  exact ⟨T.biUnion id, ⟨T, tp, ct, rfl⟩, hit⟩

/-- Lemma 4.9 (lem:balanced), paper.tex 1513-1516, functional part. The hypothesis `B ⊆ V(J)`
of the statement is not used. -/
theorem balanced_holds : Statement.balanced := by
  unfold Statement.balanced
  intro V _ _ G _ ehf J B free _ bound
  exact search_spec ehf (centerHits_of_hubFree ehf free) (localHits_of_hubFree ehf free)
    (Finset.Subset.refl J) B bound

/-- Sec. 3.2, paper.tex 960-970, with the two bramble inputs as hypotheses: in a connected set
`D` whose boundary has independence number at most `2K+1`, the block choice of the paper
succeeds; the new set is a nonempty subset of `D` of independence number at most `K`, and
every component of the rest of `D` has a boundary of independence number at most `2K+1`. -/
theorem chooseBlock_spec (ehf : EvenHoleFree G) {U D : Finset V} (centers : CenterHits G U)
    (loc : LocalHits G U) (du : D ⊆ U) (conn : Joined G D)
    (small : alpha G (rim G U D) ≤ 2*10074+1) :
    ∃ T, chooseBlock G U D = some T ∧ T ⊆ D ∧ T.Nonempty ∧ alpha G T ≤ 10074 ∧
      ∀ E, Piece G (D \ T) E → alpha G (rim G U E) ≤ 2*10074+1 := by
  have sub : D ∪ rim G U D ⊆ U := Finset.union_subset du Finset.inter_subset_left
  obtain ⟨S, found, _, bal, size⟩ := search_spec ehf centers loc sub (rim G U D) small
  have hit : Hits (Heavy G (D ∪ rim G U D) (rim G U D) 10074) S := hits_of_balanced bal
  refine ⟨retainBlock D S, ?_, retainBlock_correct G (by decide) conn size hit⟩
  show (search G (D ∪ rim G U D) (rim G U D)).map (retainBlock D) = _
  exact congrArg (Option.map (retainBlock D)) found

end Search

/-! ## Theorem 4.10 -/

section Ordering

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every vertex of a partitioned set lies in a part. -/
theorem parts_mem {cs : List (Finset V)} {S : Finset V} (parts : Parts G cs S) :
    ∀ a ∈ S, ∃ C ∈ cs, a ∈ C := by
  induction parts with
  | nil =>
    intro a ha
    exact absurd ha (Finset.notMem_empty a)
  | @cons C D cs dis anti rest ih =>
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact ⟨C, List.mem_cons_self, h⟩
    · obtain ⟨E, he, ae⟩ := ih a h
      exact ⟨E, List.mem_cons_of_mem _ he, ae⟩

/-- A part is closed under adjacency in the partitioned set (copy of the private lemma
`part_closed`, OrderedGoal 2505). -/
theorem parts_closed {S C : Finset V} {cs : List (Finset V)}
    (parts : Parts G cs S) (hc : C ∈ cs) :
    C ⊆ S ∧ ∀ z ∈ C, ∀ t ∈ S, G.Adj z t → t ∈ C := by
  induction parts with
  | nil => simp at hc
  | @cons A B cs _ anti _ ih =>
    rcases List.mem_cons.mp hc with eq | tail
    · subst C
      refine ⟨Finset.subset_union_left, ?_⟩
      intro z hz t ht edge
      rcases Finset.mem_union.mp ht with ha | hb
      · exact ha
      · exact False.elim (anti z hz t hb edge)
    · obtain ⟨sub, closed⟩ := ih tail
      refine ⟨sub.trans Finset.subset_union_right, ?_⟩
      intro z hz t ht edge
      rcases Finset.mem_union.mp ht with ha | hb
      · exact False.elim (anti t ha z (sub hz) (G.adj_symm edge))
      · exact closed z hz t hb edge

/-- If the parts are connected, every component of the partitioned set is a part. -/
theorem parts_piece_mem {cs : List (Finset V)} {S C : Finset V} (parts : Parts G cs S)
    (conn : ∀ D ∈ cs, Joined G D) (piece : Piece G S C) : C ∈ cs := by
  obtain ⟨x, hx⟩ := piece.2.1.1
  obtain ⟨D, hd, xd⟩ := parts_mem parts x (piece.1 hx)
  obtain ⟨ds, closed⟩ := parts_closed parts hd
  have pd : Piece G S D := ⟨ds, conn D hd, closed⟩
  have e : C = D := Finset.Subset.antisymm
    (piece_absorbs pd piece.1 piece.2.1 ⟨x, hx, xd⟩)
    (piece_absorbs piece ds (conn D hd) ⟨x, xd, hx⟩)
  rw [e]
  exact hd

/-- The boundary of a live component has independence number at most `L = 3K+1`. -/
theorem live_bound {U C R : Finset V} (live : LiveBlock G U C R) :
    alpha G (rim G U C) ≤ 30223 := by
  obtain ⟨_, _, D, _, _, old, size, inc, _⟩ := live
  have width := alpha_cover G inc
  omega

/-- When the current set `R` misses the component `C`, the block choice of the paper succeeds
and its result keeps the invariant. -/
theorem fresh_block (ehf : EvenHoleFree G) {U C R : Finset V} (centers : CenterHits G U)
    (loc : LocalHits G U) (live : LiveBlock G U C R) (out : ¬ (C ∩ R).Nonempty) :
    ∃ T, chooseBlock G U C = some T ∧ T ⊆ C ∧ T.Nonempty ∧ LiveBlock G U C T := by
  have small := live_exhausted G live out
  obtain ⟨T, found, tc, ne, size, bound⟩ :=
    chooseBlock_spec ehf centers loc live.1 live.2.1 small
  exact ⟨T, found, tc, ne, live.1, live.2.1, C, live.1, Finset.Subset.refl _, small, size,
    Finset.subset_union_left, bound⟩

/-- One round of the procedure: after `v ∈ C ∩ T` is removed, the new list of pairs partitions
the remaining vertices and keeps the invariant. -/
theorem next_state {U C T X : Finset V} {v : V} {tail : List (Finset V × Finset V)}
    (live : LiveBlock G U C T) (vc : v ∈ C) (vt : v ∈ T)
    (dis : Disjoint C X) (anti : Anticomplete G C X)
    (rest : Parts G (tail.map Prod.fst) X) (valid : ∀ q ∈ tail, LiveBlock G U q.1 q.2) :
    Parts G ((queueWith (scanPieces G (C.erase v)) T ++ tail).map Prod.fst)
        ((C ∪ X).erase v) ∧
      ∀ q ∈ queueWith (scanPieces G (C.erase v)) T ++ tail, LiveBlock G U q.1 q.2 := by
  have proj : (queueWith (scanPieces G (C.erase v)) T ++ tail).map Prod.fst =
      scanPieces G (C.erase v) ++ tail.map Prod.fst := by
    rw [List.map_append, queue_domains]
  have children : Parts G (scanPieces G (C.erase v)) (C.erase v) := (scanPieces_spec G _).1
  have good := live_children G live vc vt
  constructor
  · have out : v ∉ X := Finset.disjoint_left.mp dis vc
    rw [proj, Finset.erase_union_distrib, Finset.erase_eq_of_notMem out]
    refine queue_parts G children rest (dis.mono_left (Finset.erase_subset _ _)) ?_
    exact fun x hx y hy => anti x (Finset.mem_erase.mp hx).2 y hy
  · intro z hz
    rcases List.mem_append.mp hz with new | old
    · obtain ⟨D, mem, rfl⟩ := List.mem_map.mp new
      exact good D mem
    · exact valid z old

/-- One round of a run: if the rest of the run orders the remaining vertices with the bound,
so does the run. -/
theorem step_all {U C R T S : Finset V} {v : V} {tail : List (Finset V × Finset V)}
    {out : List V} (live : LiveBlock G U C T) (vc : v ∈ C) (vt : v ∈ T)
    (parts : Parts G (((C, R) :: tail).map Prod.fst) S)
    (valid : ∀ q ∈ tail, LiveBlock G U q.1 q.2)
    (ih : ∀ S', Parts G ((queueWith (scanPieces G (C.erase v)) T ++ tail).map Prod.fst) S' →
      (∀ q ∈ queueWith (scanPieces G (C.erase v)) T ++ tail, LiveBlock G U q.1 q.2) →
      out.Nodup ∧ out.toFinset = S' ∧
        ∀ i ≤ out.length, ∀ C', Piece G (S' \ (out.take i).toFinset) C' →
          alpha G (rim G U C') ≤ 30223) :
    (v :: out).Nodup ∧ (v :: out).toFinset = S ∧
      ∀ i ≤ (v :: out).length, ∀ C', Piece G (S \ ((v :: out).take i).toFinset) C' →
        alpha G (rim G U C') ≤ 30223 := by
  change Parts G (C :: tail.map Prod.fst) S at parts
  cases parts with
  | @cons _ X _ dis anti restp =>
    obtain ⟨cut, newValid⟩ := next_state live vc vt dis anti restp valid
    obtain ⟨nodup, fin, bound⟩ := ih _ cut newValid
    have inS : v ∈ C ∪ X := Finset.mem_union_left _ vc
    have notin : v ∉ out := by
      intro h
      have m : v ∈ out.toFinset := List.mem_toFinset.mpr h
      rw [fin] at m
      exact Finset.notMem_erase v _ m
    refine ⟨List.nodup_cons.mpr ⟨notin, nodup⟩, ?_, ?_⟩
    · rw [List.toFinset_cons, fin, Finset.insert_erase inS]
    · intro i hi C' piece
      rcases i with _ | i
      · have e : (C ∪ X) \ ((v :: out).take 0).toFinset = C ∪ X := by
          rw [List.take_zero, List.toFinset_nil, Finset.sdiff_empty]
        have piece' : Piece G (C ∪ X) C' :=
          Eq.mp (congrArg (fun A => Piece G A C') e) piece
        have conn : ∀ D ∈ C :: tail.map Prod.fst, Joined G D := by
          intro D hd
          rcases List.mem_cons.mp hd with h | h
          · rw [h]
            exact live.2.1
          · obtain ⟨q, hq, e'⟩ := List.mem_map.mp h
            rw [← e']
            exact (valid q hq).2.1
        have mem := parts_piece_mem (Parts.cons dis anti restp) conn piece'
        rcases List.mem_cons.mp mem with h | h
        · rw [h]
          exact live_bound live
        · obtain ⟨q, hq, e'⟩ := List.mem_map.mp h
          rw [← e']
          exact live_bound (valid q hq)
      · have e : (C ∪ X) \ ((v :: out).take (i+1)).toFinset =
            (C ∪ X).erase v \ (out.take i).toFinset := by
          rw [List.take_succ_cons, List.toFinset_cons]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        have piece' : Piece G ((C ∪ X).erase v \ (out.take i).toFinset) C' :=
          Eq.mp (congrArg (fun A => Piece G A C') e) piece
        have hi' : i ≤ out.length := Nat.le_of_succ_le_succ hi
        exact bound i hi' C' piece'

/-- Theorem 4.10, second half, with the two bramble inputs as hypotheses: every run of the
procedure from a list of pairs that partitions `S` into live components outputs every vertex
of `S` once, and after every number of steps all components of the remaining vertices have a
boundary of independence number at most `L`. -/
theorem orderRun_all (ehf : EvenHoleFree G) {U : Finset V} (centers : CenterHits G U)
    (loc : LocalHits G U) {pending : List (Finset V × Finset V)} {out : List V}
    (run : OrderRun G U pending out) :
    ∀ S, Parts G (pending.map Prod.fst) S → (∀ q ∈ pending, LiveBlock G U q.1 q.2) →
      out.Nodup ∧ out.toFinset = S ∧
        ∀ i ≤ out.length, ∀ C, Piece G (S \ (out.take i).toFinset) C →
          alpha G (rim G U C) ≤ 30223 := by
  induction run with
  | done =>
    intro S parts _
    change Parts G [] S at parts
    cases parts
    refine ⟨List.nodup_nil, List.toFinset_nil, ?_⟩
    intro i _ C piece
    obtain ⟨x, hx⟩ := piece.2.1.1
    have h := piece.1 hx
    exact absurd (Finset.mem_sdiff.mp h).1 (Finset.notMem_empty x)
  | @keep C T rest out meet run ih =>
    intro S parts valid
    obtain ⟨vc, vt⟩ := Finset.mem_inter.mp ((C ∩ T).min'_mem meet)
    exact step_all (valid (C, T) List.mem_cons_self) vc vt parts
      (fun q h => valid q (List.mem_cons_of_mem _ h)) ih
  | @fresh C T T' rest out miss found meet run ih =>
    intro S parts valid
    have live := valid (C, T) List.mem_cons_self
    have gone : ¬ (C ∩ T).Nonempty := by
      rw [miss]
      exact Finset.not_nonempty_empty
    obtain ⟨T0, found0, _, _, liveT⟩ := fresh_block ehf centers loc live gone
    have e : T0 = T' := Option.some.inj (found0.symm.trans found)
    rw [e] at liveT
    obtain ⟨vc, vt⟩ := Finset.mem_inter.mp ((C ∩ T').min'_mem meet)
    exact step_all liveT vc vt parts (fun q h => valid q (List.mem_cons_of_mem _ h)) ih

/-- Theorem 4.10, first half, with the two bramble inputs as hypotheses: the procedure has a
run from every list of pairs that partitions a set into live components. -/
theorem orderRun_exists (ehf : EvenHoleFree G) {U : Finset V} (centers : CenterHits G U)
    (loc : LocalHits G U) (k : ℕ) :
    ∀ (S : Finset V) (pending : List (Finset V × Finset V)), S.card < k →
      Parts G (pending.map Prod.fst) S → (∀ q ∈ pending, LiveBlock G U q.1 q.2) →
      ∃ out, OrderRun G U pending out := by
  induction k with
  | zero =>
    intro S pending enough _ _
    omega
  | succ k ih =>
    intro S pending enough parts valid
    cases pending with
    | nil => exact ⟨[], OrderRun.done⟩
    | cons q tail =>
      obtain ⟨C, R⟩ := q
      change Parts G (C :: tail.map Prod.fst) S at parts
      have live : LiveBlock G U C R := valid (C, R) List.mem_cons_self
      have later : ∀ q ∈ tail, LiveBlock G U q.1 q.2 :=
        fun q h => valid q (List.mem_cons_of_mem _ h)
      cases parts with
      | @cons _ X _ dis anti restp =>
        by_cases more : (C ∩ R).Nonempty
        · obtain ⟨vc, vr⟩ := Finset.mem_inter.mp ((C ∩ R).min'_mem more)
          obtain ⟨cut, newValid⟩ := next_state live vc vr dis anti restp later
          have drop := Finset.card_erase_add_one (Finset.mem_union_left X vc)
          obtain ⟨out, run⟩ := ih _ _ (by omega) cut newValid
          exact ⟨_, OrderRun.keep more run⟩
        · obtain ⟨T, found, tc, ne, liveT⟩ := fresh_block ehf centers loc live more
          have meet : (C ∩ T).Nonempty := by
            obtain ⟨t, ht⟩ := ne
            exact ⟨t, Finset.mem_inter.mpr ⟨tc ht, ht⟩⟩
          obtain ⟨vc, vt⟩ := Finset.mem_inter.mp ((C ∩ T).min'_mem meet)
          obtain ⟨cut, newValid⟩ := next_state liveT vc vt dis anti restp later
          have drop := Finset.card_erase_add_one (Finset.mem_union_left X vc)
          obtain ⟨out, run⟩ := ih _ _ (by omega) cut newValid
          exact ⟨_, OrderRun.fresh (Finset.not_nonempty_iff_eq_empty.mp more) found meet run⟩

/-- Theorem 4.10 (thm:order), paper.tex 1546-1551, functional part. -/
theorem order_holds : Statement.order := by
  unfold Statement.order
  intro V _ _ G _ ehf U free
  have centers := centerHits_of_hubFree ehf free
  have loc := localHits_of_hubFree ehf free
  obtain ⟨parts, pieces⟩ := scanPieces_spec G U
  have proj : (queueWith (scanPieces G U) ∅).map Prod.fst = scanPieces G U :=
    queue_domains _ _
  have init : ∀ q ∈ queueWith (scanPieces G U) ∅, LiveBlock G U q.1 q.2 := by
    intro q hq
    obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hq
    exact live_root G (pieces C hc)
  have parts' : Parts G ((queueWith (scanPieces G U) ∅).map Prod.fst) U := by
    rw [proj]
    exact parts
  constructor
  · exact orderRun_exists ehf centers loc (U.card + 1) U _ (Nat.lt_succ_self _) parts' init
  · intro ord run
    obtain ⟨nodup, fin, bound⟩ := orderRun_all ehf centers loc run U parts' init
    exact ⟨⟨nodup, fin⟩, bound⟩

end Ordering

/-! ## The chosen pair -/

section Chosen

/-- paper.tex 1443 and 462, from Lemma 4.2 (`minimal_cover`, OrderedGoal 2124) and the second
sentence of Lemma 4.5, which is a hypothesis here. -/
theorem chosenHubFree_of_noHubSubset (sub : Statement.noHubSubset) :
    Statement.chosenHubFree := by
  unfold Statement.chosenHubFree
  unfold Statement.noHubSubset at sub
  intro V _ _ G _ ehf x r edge minimal
  have cover := minimal_cover G ehf edge minimal.2
  apply sub G ehf (EHFMinimumEdge.host G x (touched G x r)) (touched G x r)
  · intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
  · intro v hv
    exact (covered_iff_coveredIn _ v).mp (cover v hv)

end Chosen

/-! ## From an even-hole-free graph to an even-hole-free induced subgraph -/

section Restrict

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (J : Finset V)

/-- The graph on `V` whose edges are the edges of `G` with both ends in `J`. -/
def restrictTo : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => G.Adj u v ∧ u ∈ J ∧ v ∈ J

/-- Adjacency in `restrictTo G J`. -/
theorem restrict_adj {u v : V} : (restrictTo G J).Adj u v ↔ G.Adj u v ∧ u ∈ J ∧ v ∈ J := by
  unfold restrictTo
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

instance restrictTo.decRel : DecidableRel (restrictTo G J).Adj :=
  fun u v => decidable_of_iff _ (restrict_adj G J).symm

/-- On `J` the two graphs agree. -/
theorem adj_in {u v : V} (hu : u ∈ J) (hv : v ∈ J) : (restrictTo G J).Adj u v ↔ G.Adj u v :=
  (restrict_adj G J).trans ⟨fun h => h.1, fun h => ⟨h, hu, hv⟩⟩

/-- If `G[J]` has no even hole, `restrictTo G J` is even-hole-free. -/
theorem restrict_ehf (ehf : EvenHoleFreeOn G J) : EvenHoleFree (restrictTo G J) := by
  rw [evenHoleFree_iff]
  intro p n rim even
  have long := rim.long
  have inJ : ∀ i < n, p i ∈ J := by
    intro i hi
    by_cases last : i + 1 < n
    · have adj := (rim.pair i (i+1) (by omega) last).2.mpr (Or.inl rfl)
      exact ((restrict_adj G J).mp adj).2.1
    · have adj := (rim.pair 0 i (by omega) hi).2.mpr (Or.inr ⟨rfl, by omega⟩)
      exact ((restrict_adj G J).mp adj).2.2
  refine ehf p n ⟨rim.long, inJ, ?_⟩ even
  intro i j lt hj
  obtain ⟨ne, edge⟩ := rim.pair i j lt hj
  exact ⟨ne, (adj_in G J (inJ i (by omega)) (inJ j hj)).symm.trans edge⟩

/-- An induced path of `restrictTo G J` in `J` is an induced path of `G[J]`. -/
theorem restrict_onPath {p : ℕ → V} {n : ℕ} (path : OnPath (restrictTo G J) J p n) :
    OnPath G J p n :=
  ⟨path.1, fun i j ij jn => ⟨(path.2 i j ij jn).1,
    (adj_in G J (path.1 i (by omega)) (path.1 j jn)).symm.trans (path.2 i j ij jn).2⟩⟩

/-- A hub of `restrictTo G J` in `J` is a hub of `G[J]`. -/
theorem restrict_hub {v : V} (hub : IsHub (restrictTo G J) J v) : IsHub G J v := by
  rcases hub with ⟨p, n, ⟨rim, cj, off, three⟩, noPath, noEdge⟩ | ⟨a, b₁, b₃, S, g, d, L⟩
  · refine Or.inl ?_
    have rimG : Rim G J p n := ⟨rim.long, rim.inside, fun i j lt hj =>
      ⟨(rim.pair i j lt hj).1,
        (adj_in G J (rim.inside i (by omega)) (rim.inside j hj)).symm.trans
          (rim.pair i j lt hj).2⟩⟩
    have same : rimNeighbors (restrictTo G J) p n v = rimNeighbors G p n v := by
      ext u
      rw [mem_rimNeighbors (G := restrictTo G J), mem_rimNeighbors (G := G)]
      constructor
      · rintro ⟨⟨i, hi, e⟩, adj⟩
        exact ⟨⟨i, hi, e⟩, ((restrict_adj G J).mp adj).1⟩
      · rintro ⟨⟨i, hi, e⟩, adj⟩
        refine ⟨⟨i, hi, e⟩, (adj_in G J cj ?_).mpr adj⟩
        rw [← e]
        exact rim.inside i hi
    have inJ : ∀ u ∈ rimNeighbors G p n v, u ∈ J := by
      intro u hu
      obtain ⟨⟨i, hi, e⟩, _⟩ := (mem_rimNeighbors (G := G)).mp hu
      rw [← e]
      exact rim.inside i hi
    rw [same] at three noPath noEdge
    refine ⟨p, n, ⟨rimG, cj, off, three⟩, ?_, ?_⟩
    · rintro ⟨x, y, z, xy, yz, xz, eq, a1, a2, n3⟩
      have hx : x ∈ J := inJ x (by rw [eq]; simp)
      have hy : y ∈ J := inJ y (by rw [eq]; simp)
      have hz : z ∈ J := inJ z (by rw [eq]; simp)
      exact noPath ⟨x, y, z, xy, yz, xz, eq, (adj_in G J hx hy).mpr a1,
        (adj_in G J hy hz).mpr a2, fun h => n3 ((adj_in G J hx hz).mp h)⟩
    · rintro ⟨x, y, z, xy, yz, xz, eq, a1, n2, n3⟩
      have hx : x ∈ J := inJ x (by rw [eq]; simp)
      have hy : y ∈ J := inJ y (by rw [eq]; simp)
      have hz : z ∈ J := inJ z (by rw [eq]; simp)
      exact noEdge ⟨x, y, z, xy, yz, xz, eq, (adj_in G J hx hy).mpr a1,
        fun h => n2 ((adj_in G J hy hz).mp h), fun h => n3 ((adj_in G J hx hz).mp h)⟩
  · refine Or.inr ?_
    have q1J : ∀ i, i ≤ S.n₁ → S.q₁ i ∈ J := fun i hi => S.path₁.1 i (by omega)
    have q3J : ∀ i, i ≤ S.n₃ → S.q₃ i ∈ J := fun i hi => S.path₃.1 i (by omega)
    have gJ : ∀ i, i ≤ d → g i ∈ J := fun i hi => L.path.1 i (by omega)
    have vJ : v ∈ J := S.corner
    let S' : EHFHub.ShortPyramid G J a b₁ v b₃ :=
      { n₁ := S.n₁,
        q₁ := S.q₁,
        n₃ := S.n₃,
        q₃ := S.q₃,
        corner := S.corner,
        path₁ := restrict_onPath G J S.path₁,
        path₃ := restrict_onPath G J S.path₃,
        first₁ := S.first₁,
        last₁ := S.last₁,
        first₃ := S.first₃,
        last₃ := S.last₃,
        long₁ := S.long₁,
        long₃ := S.long₃,
        off₁ := fun i hi => ⟨(S.off₁ i hi).1,
          (adj_in G J vJ (q1J i hi)).symm.trans (S.off₁ i hi).2⟩,
        off₃ := fun i hi => ⟨(S.off₃ i hi).1,
          (adj_in G J vJ (q3J i hi)).symm.trans (S.off₃ i hi).2⟩,
        apart := fun i i1 hi j j1 hj => ⟨(S.apart i i1 hi j j1 hj).1,
          (adj_in G J (q1J i hi) (q3J j hj)).symm.trans (S.apart i i1 hi j j1 hj).2⟩ }
    have touch : ∃ j, 1 ≤ j ∧ j < S.n₁ ∧ G.Adj (g d) (S.q₁ j) := by
      obtain ⟨j, lo, hj, adj⟩ := L.touch
      exact ⟨j, lo, hj, (adj_in G J (gJ d le_rfl) (q1J j (by omega))).mp adj⟩
    have loads : EHFHub.Loads G S' g d :=
      ⟨restrict_onPath G J L.path, L.fresh₁,
        fun i hi j hj => ⟨(L.clear₃ i hi j hj).1,
          fun adj => (L.clear₃ i hi j hj).2 ((adj_in G J (gJ i hi) (q3J j hj)).mpr adj)⟩,
        fun i hi => ⟨(L.atCorner i hi).1,
          (adj_in G J vJ (gJ i hi)).symm.trans (L.atCorner i hi).2⟩,
        touch,
        fun i hi j hj adj =>
          L.prior i hi j hj
            ((adj_in G J (gJ i (Nat.le_of_lt hi)) (q1J j (Nat.le_of_lt hj))).mpr adj)⟩
    exact ⟨a, b₁, b₃, S', g, d, loads⟩

/-- If `G[J]` is hub-free, so is `J` in `restrictTo G J`. -/
theorem restrict_hubFree (free : HubFree G J) : HubFree (restrictTo G J) J :=
  fun v hv hub => free v hv (restrict_hub G J hub)

/-- A bramble of `G[J]` is a bramble of `J` in `restrictTo G J`. -/
theorem restrict_bramble {F : Finset V → Prop} (family : Bramble G J F) :
    Bramble (restrictTo G J) J F := by
  refine ⟨fun X hx => ⟨(family.1 X hx).1, ?_⟩, ?_⟩
  · have sub := (family.1 X hx).1
    have conn := (family.1 X hx).2
    refine ⟨conn.1, fun u hu v hv => ?_⟩
    obtain ⟨L, g, g0, gL, inside, edges⟩ := conn.2 u hu v hv
    exact ⟨L, g, g0, gL, inside, fun k hk =>
      (adj_in G J (sub (inside k (by omega))) (sub (inside (k+1) (by omega)))).mpr
        (edges k hk)⟩
  · intro X hx Y hy dis anti
    apply family.2 X hx Y hy dis
    intro a ha b hb adj
    exact anti a ha b hb
      ((adj_in G J ((family.1 X hx).1 ha) ((family.1 Y hy).1 hb)).mpr adj)

end Restrict

section RestrictFamily

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (J : Finset V)

/-- Every member of the family built by rules (1)-(3) of Sec. 3.2 consists of listed vertices. -/
theorem family_sub (xs : List V) : ∀ L ∈ cliqueFamilyOfList G xs, L ⊆ xs.toFinset := by
  induction xs with
  | nil =>
    intro L hL
    rw [cliqueFamilyOfList] at hL
    rw [Finset.mem_singleton.mp hL]
    exact Finset.empty_subset _
  | cons v ys ih =>
    intro L hL
    rw [cliqueFamilyOfList] at hL
    rw [List.toFinset_cons]
    rcases Finset.mem_insert.mp hL with e | more
    · rw [e]
      exact Finset.empty_subset _
    rcases Finset.mem_union.mp more with grown | seed
    · obtain ⟨K, hK, e⟩ := Finset.mem_image.mp grown
      rw [← e]
      unfold poolGrow
      by_cases full : ∀ x ∈ K, G.Adj v x
      · rw [if_pos full]
        exact Finset.insert_subset_insert v (ih K hK)
      · rw [if_neg full]
        exact (ih K hK).trans (Finset.subset_insert _ _)
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.mp seed
      rw [← e]
      unfold poolSeed
      exact Finset.insert_subset_insert v (Finset.filter_subset _ _)

/-- The family built by rules (1)-(3) from vertices of `J` is the same in `G` and in
`restrictTo G J`. -/
theorem family_restrict (xs : List V) (sub : xs.toFinset ⊆ J) :
    cliqueFamilyOfList (restrictTo G J) xs = cliqueFamilyOfList G xs := by
  induction xs with
  | nil =>
    rw [cliqueFamilyOfList, cliqueFamilyOfList]
  | cons v ys ih =>
    rw [List.toFinset_cons] at sub
    have vJ : v ∈ J := sub (Finset.mem_insert_self _ _)
    have ysJ : ys.toFinset ⊆ J := (Finset.subset_insert _ _).trans sub
    have e1 : (cliqueFamilyOfList G ys).image (poolGrow (restrictTo G J) v) =
        (cliqueFamilyOfList G ys).image (poolGrow G v) := by
      apply Finset.image_congr
      intro L hL
      have inL : ∀ x ∈ L, x ∈ J := fun x hx => ysJ (family_sub G ys L (Finset.mem_coe.mp hL) hx)
      show poolGrow (restrictTo G J) v L = poolGrow G v L
      unfold poolGrow
      by_cases full : ∀ x ∈ L, G.Adj v x
      · have full' : ∀ x ∈ L, (restrictTo G J).Adj v x :=
          fun x hx => (adj_in G J vJ (inL x hx)).mpr (full x hx)
        rw [if_pos full, if_pos full']
      · have full' : ¬ ∀ x ∈ L, (restrictTo G J).Adj v x :=
          fun h => full (fun x hx => (adj_in G J vJ (inL x hx)).mp (h x hx))
        rw [if_neg full, if_neg full']
    have e2 : ys.toFinset.filter (fun u => ¬ (restrictTo G J).Adj v u) =
        ys.toFinset.filter (fun u => ¬ G.Adj v u) :=
      Finset.filter_congr (fun u hu => not_congr (adj_in G J vJ (ysJ hu)))
    have e3 : (ys.toFinset.filter (fun u => ¬ G.Adj v u)).image
          (poolSeed (restrictTo G J) ys.toFinset v) =
        (ys.toFinset.filter (fun u => ¬ G.Adj v u)).image (poolSeed G ys.toFinset v) := by
      apply Finset.image_congr
      intro u hu
      have uJ : u ∈ J := ysJ (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
      show poolSeed (restrictTo G J) ys.toFinset v u = poolSeed G ys.toFinset v u
      unfold poolSeed
      exact congrArg (insert v) (Finset.filter_congr (fun x hx =>
        and_congr (adj_in G J vJ (ysJ hx)) (adj_in G J uJ (ysJ hx))))
    have e23 : (ys.toFinset.filter (fun u => ¬ (restrictTo G J).Adj v u)).image
          (poolSeed (restrictTo G J) ys.toFinset v) =
        (ys.toFinset.filter (fun u => ¬ G.Adj v u)).image (poolSeed G ys.toFinset v) := by
      rw [e2]
      exact e3
    rw [cliqueFamilyOfList, cliqueFamilyOfList, ih ysJ, e1, e23]

/-- `𝒞(J)` is the same in `G` and in `restrictTo G J`. -/
theorem cliqueFamily_restrict : cliqueFamily (restrictTo G J) J = cliqueFamily G J := by
  unfold cliqueFamily
  exact family_restrict G J _ (Finset.sort_toFinset J (· ≤ ·)).subset

/-- lem:globalhit as restated in Sec. 6.4, paper.tex 3614-3616: Lemma 4.8 for an induced
subgraph `G[J]` that is hub-free and even-hole-free, in an arbitrary graph `G`. -/
theorem globalHitRestated_holds : Statement.globalHitRestated := by
  unfold Statement.globalHitRestated
  intro V _ _ G _ J free ehf F family
  have ehf' := restrict_ehf G J ehf
  obtain ⟨T, tp, ct, hit⟩ := pool_hits_of_hubFree (G := restrictTo G J) ehf'
    (restrict_hubFree G J free) (Finset.Subset.refl J) (cliqueFamily_covers ehf' J)
    (restrict_bramble G J family)
  rw [cliqueFamily_restrict] at tp
  exact ⟨T, tp, ct, hit⟩

end RestrictFamily

end EHFPaper
