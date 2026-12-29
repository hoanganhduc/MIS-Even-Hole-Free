import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal

/-!
# Section 6.2 statements from their OrderedGoal counterparts

Global forms (whole graph even-hole-free) of lem:centres, lem:pyramid-separation,
lem:five-terminals, lem:segment-separation, and the facts on `β(X)` (paper.tex 3162-3167).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Centres

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem p1_mem_rim {U D : Finset V} {t : V} :
    t ∈ rim G U D ↔ t ∈ U ∧ t ∉ D ∧ ∃ z ∈ D, G.Adj z t := by
  rw [rim, Finset.mem_inter, mem_setNbhd G]

theorem p1_mem_closed {J C : Finset V} {z : V} :
    z ∈ closedSetNbhdIn G J C ↔ z ∈ C ∨ z ∈ rim G J C := by
  unfold closedSetNbhdIn
  exact Finset.mem_union

theorem p1_mem_closedNbhdIn {J : Finset V} {c z : V} :
    z ∈ closedNbhdIn G J c ↔ z = c ∨ (z ∈ J ∧ G.Adj c z) := by
  simp only [closedNbhdIn, nbhd, Finset.mem_insert, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem p1_reaches {J C : Finset V} {x : V} (mem : x ∈ closedSetNbhdIn G J C) :
    ReachesCenter G x C := by
  rcases p1_mem_closed.mp mem with xc | xr
  · exact Or.inl xc
  · obtain ⟨_, _, z, zc, adj⟩ := p1_mem_rim.mp xr
    exact Or.inr ⟨z, zc, adj.symm⟩

/-- `J - N[Y]` in the paper's form is `remaining G J Y`. -/
theorem p1_sdiff_closed (J Y : Finset V) :
    J \ closedSetNbhdIn G J Y = remaining G J Y := by
  ext z
  rw [Finset.mem_sdiff, mem_remaining G]
  constructor
  · rintro ⟨zj, nz⟩
    refine ⟨zj, ?_⟩
    intro a ha
    have zy : z ∉ Y := fun h => nz (p1_mem_closed.mpr (Or.inl h))
    refine ⟨fun e => zy (by rw [e]; exact ha), ?_⟩
    intro adj
    exact nz (p1_mem_closed.mpr (Or.inr (p1_mem_rim.mpr ⟨zj, zy, a, ha, adj⟩)))
  · rintro ⟨zj, h⟩
    refine ⟨zj, ?_⟩
    intro mem
    rcases p1_mem_closed.mp mem with zy | zr
    · exact (h z zy).1 rfl
    · obtain ⟨_, _, a, ha, adj⟩ := p1_mem_rim.mp zr
      exact (h a ha).2 adj

/-- `J - (N[a] ∪ N[b])` in the paper's form is `remaining G J {a, b}`. -/
theorem p1_sdiff_two (J : Finset V) (a b : V) :
    J \ (closedNbhdIn G J a ∪ closedNbhdIn G J b) = remaining G J {a, b} := by
  ext z
  rw [Finset.mem_sdiff, mem_remaining G]
  have key (c : V) (zj : z ∈ J) : z ∉ closedNbhdIn G J c ↔ z ≠ c ∧ ¬ G.Adj c z := by
    rw [p1_mem_closedNbhdIn]
    constructor
    · intro h
      exact ⟨fun e => h (Or.inl e), fun adj => h (Or.inr ⟨zj, adj⟩)⟩
    · rintro ⟨ne, na⟩ (e | ⟨_, adj⟩)
      · exact ne e
      · exact na adj
  constructor
  · rintro ⟨zj, nz⟩
    refine ⟨zj, ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with e | hc'
    · rw [e]
      exact (key a zj).mp (fun h => nz (Finset.mem_union_left _ h))
    · rw [Finset.mem_singleton.mp hc']
      exact (key b zj).mp (fun h => nz (Finset.mem_union_right _ h))
  · rintro ⟨zj, h⟩
    refine ⟨zj, ?_⟩
    intro mem
    rcases Finset.mem_union.mp mem with ma | mb
    · exact (key a zj).mpr (h a (Finset.mem_insert_self _ _)) ma
    · exact (key b zj).mpr
        (h b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) mb

/-- A connected subset of `S` that meets a component of `S` lies in it. -/
theorem p1_joined_in_piece {S C D : Finset V} {x : V} (piece : Piece G S C)
    (conn : Joined G D) (sub : D ⊆ S) (xd : x ∈ D) (xc : x ∈ C) : D ⊆ C := by
  intro v hv
  obtain ⟨n, p, first, last, inside, edges⟩ := conn.2 x xd v hv
  have along (i : ℕ) (hi : i ≤ n) : p i ∈ C := by
    induction i with
    | zero =>
      rw [first]
      exact xc
    | succ j ih =>
      have lt : j < n := hi
      exact piece.2.2 (p j) (ih (Nat.le_of_lt lt)) (p (j + 1)) (sub (inside _ hi)) (edges j lt)
  exact last ▸ along n le_rfl

/-- Two components of `S` with a common vertex are equal. -/
theorem p1_piece_eq {S C D : Finset V} {x : V} (pc : Piece G S C) (pd : Piece G S D)
    (xc : x ∈ C) (xd : x ∈ D) : C = D :=
  Finset.Subset.antisymm (p1_joined_in_piece pd pc.2.1 pc.1 xc xd)
    (p1_joined_in_piece pc pd.2.1 pd.1 xd xc)

/-- A set that does not hit a family misses one of its members. -/
theorem p1_alive {F : Finset V → Prop} {X : Finset V} (nh : ¬ Hits F X) :
    ∃ M, F M ∧ Disjoint M X := by
  by_contra no
  apply nh
  intro M fm
  by_contra none
  apply no
  refine ⟨M, fm, Finset.disjoint_left.mpr ?_⟩
  intro z zm zx
  exact none ⟨z, zm, zx⟩

/-- `SegmentSeparation` (OrderedGoal 4082) for a hub-free vertex set of an even-hole-free
graph; the chain of `centerHits_of_hubFree` without its last step. -/
theorem p1_segSep (ehf : EvenHoleFree G) {U : Finset V} (free : HubFree G U) :
    SegmentSeparation G U := by
  have geometry : ∀ W ⊆ U, NoSplitTriple G W ∧ BridgeCut G W := by
    intro W sub
    have fw := hubFree_mono G sub free
    exact ⟨noSplitTriple_of_hubFree fw,
      bridge_cut_of_frames G
        (frames_of_shape G (labelChoice_of_hubFree ehf fw) (bridge_shape G W))⟩
  exact separation_of_anchors G ehf (anchors_of_bridge G ehf geometry)

/-- The set `B` of Sec. 6.2.2 lies off the path in the sense of OrderedGoal. -/
theorem p1_off {J B : Finset V} {p : ℕ → V} {n : ℕ} (pas : PathAndSet G J p n B) :
    B ⊆ offPath G J p (n + 1) := by
  obtain ⟨_, bj, _, offB⟩ := pas
  intro b hb
  refine (mem_offPath G).mpr ⟨bj hb, ?_⟩
  intro i hi
  obtain ⟨ne, na⟩ := offB b hb i (by omega)
  exact ⟨ne, fun e => na e.symm⟩

/-- A common neighbor of the path and `B` is a `Terminal` of OrderedGoal (4056). -/
theorem p1_terminal {J B : Finset V} {p : ℕ → V} {n : ℕ} {v : V}
    (hv : v ∈ commonNbrs G J p n B) : Terminal G J B p (n + 1) v := by
  have c : v ∈ rim G J (pathVertices p n) ∩ rim G J B := hv
  obtain ⟨hp, hb⟩ := Finset.mem_inter.mp c
  obtain ⟨vj, np, z, zp, zadj⟩ := p1_mem_rim.mp hp
  obtain ⟨_, nb, b, bb, badj⟩ := p1_mem_rim.mp hb
  obtain ⟨k, _, kn, zk⟩ := mem_pathPortion.mp zp
  refine ⟨vj, nb, ?_, ⟨b, bb, badj⟩, ⟨k, Nat.zero_le _, kn, by rw [← zk]; exact zadj⟩⟩
  intro i hi eq
  exact np (mem_pathPortion.mpr ⟨i, Nat.zero_le _, hi, eq⟩)

end Centres

/-- lem:centres (paper.tex 2896-2898) for an even-hole-free graph: from `CenterHits`. -/
theorem centres_global : Global.centres := by
  intro V _ _ G _ J ehf free _ F family
  by_cases ne : ∃ X, F X
  · obtain ⟨C, cj, cc, hit⟩ :=
      centerHits_of_hubFree ehf free J (Finset.Subset.refl _) F family ne
    refine ⟨C, cj, cc, ?_⟩
    intro X fx
    obtain ⟨a, ac, reach⟩ := hit X fx
    rcases reach with ax | ⟨z, zx, adj⟩
    · exact ⟨a, ax, p1_mem_closed.mpr (Or.inl ac)⟩
    · by_cases zc : z ∈ C
      · exact ⟨z, zx, p1_mem_closed.mpr (Or.inl zc)⟩
      · exact ⟨z, zx, p1_mem_closed.mpr
          (Or.inr (p1_mem_rim.mpr ⟨(family.1 X fx).1 zx, zc, a, ac, adj⟩))⟩
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro X fx
    exact False.elim (ne ⟨X, fx⟩)

/-- lem:pyramid-separation (paper.tex 2917-2920) for an even-hole-free graph: from
`pyramid_separation` (OrderedGoal 7487). -/
theorem pyramidSeparation_global : Global.pyramidSeparation := by
  intro V _ _ G _ J a ehf free _ T
  obtain ⟨z, pos, sep⟩ := pyramid_separation G (labelChoice_of_hubFree ehf free) T
  refine ⟨z, pos, ?_⟩
  rintro C piece i j ij ⟨⟨k, hk, kc⟩, ⟨l, hl, lc⟩⟩
  rw [p1_sdiff_two] at piece
  have tail : ∀ (r : Fin 3) (k : ℕ), k ≤ (T.leg r).n → (T.leg r).p k ∈ C →
      (T.leg r).p k ∈ legTail G (T.leg r) := by
    intro r k hk kc
    have mem := (mem_remaining G).mp (piece.1 kc)
    have na := (mem.2 a (Finset.mem_insert_self _ _)).2
    have k0 : k ≠ 0 := fun e => na (((T.leg r).apex k hk).mpr e)
    show (T.leg r).p k ∈ pathPortion (T.leg r).p 1 ((T.leg r).n + 1)
    exact mem_pathPortion.mpr ⟨k, by omega, by omega, rfl⟩
  exact sep C piece i j ij _ (tail i k hk kc) _ (tail j l hl lc) kc lc

/-- lem:five-terminals (paper.tex 2984-2987) for an even-hole-free graph: from
`triple_of_five` (OrderedGoal 5966) after sorting the five vertices along the path. -/
theorem fiveTerminals_global : Global.fiveTerminals := by
  intro V _ _ G _ J p n B ehf _ _ pas w inj com nonadj ord
  have off := p1_off pas
  obtain ⟨path, bj, conn, offB⟩ := pas
  have term : ∀ i, Terminal G J B p (n + 1) (w i) := fun i => p1_terminal (com i)
  have sees : ∀ i, ∃ k, k ≤ n ∧ G.Adj (w i) (p k) := by
    intro i
    obtain ⟨k, _, kn, e⟩ := (term i).2.2.2.2
    exact ⟨k, by omega, e.symm⟩
  choose m mle madj using sees
  have lt_of : ∀ a b : Fin 5, m a < m b → SubpathBefore G p n (w a) (w b) := by
    intro a b lt
    have ne : a ≠ b := by
      intro e
      rw [e] at lt
      exact lt_irrefl _ lt
    rcases ord a b ne with h | h
    · exact h
    · have := h (m b) (mle b) (m a) (mle a) (madj b) (madj a)
      omega
  have minj : Function.Injective m := by
    intro a b e
    by_contra ne
    rcases ord a b ne with h | h
    · have := h (m a) (mle a) (m b) (mle b) (madj a) (madj b)
      omega
    · have := h (m b) (mle b) (m a) (mle a) (madj b) (madj a)
      omega
  have card : (Finset.univ.image m).card = 5 := by
    rw [Finset.card_image_of_injective _ minj]
    simp
  have pick : ∀ k : Fin 5, ∃ i, m i = (Finset.univ.image m).orderEmbOfFin card k := by
    intro k
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ card k)
    exact ⟨i, hi⟩
  choose σ hσ using pick
  have mono : ∀ k k' : Fin 5, k < k' → m (σ k) < m (σ k') := by
    intro k k' lt
    rw [hσ, hσ]
    exact ((Finset.univ.image m).orderEmbOfFin card).strictMono lt
  obtain ⟨w', val⟩ : ∃ w' : ℕ → V, ∀ k (h : k < 5), w' k = w (σ ⟨k, h⟩) :=
    ⟨fun k => if h : k < 5 then w (σ ⟨k, h⟩) else w (σ ⟨0, by omega⟩), fun k h => dif_pos h⟩
  have term' : ∀ i < 5, Terminal G J B p (n + 1) (w' i) := by
    intro i hi
    rw [val i hi]
    exact term _
  have order' : ∀ i j, i < j → j < 5 → Before G p (n + 1) (w' i) (w' j) := by
    intro i j ij hj
    have hi : i < 5 := by omega
    rw [val i hi, val j hj]
    have lt : m (σ ⟨i, hi⟩) < m (σ ⟨j, hj⟩) := mono ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr ij)
    have sb := lt_of _ _ lt
    refine ⟨?_, nonadj _ _, ?_⟩
    · intro e
      have same := inj e
      rw [same] at lt
      exact lt_irrefl _ lt
    · intro a b ha hb ea eb
      exact sb a (by omega) b (by omega) ea.symm eb.symm
  obtain ⟨i, j, k, ij, jk, hk, tri⟩ :=
    triple_of_five G ehf path conn off (w := w') term' order'
  have hi : i < 5 := by omega
  have hj : j < 5 := by omega
  rw [val i hi, val j hj, val k hk] at tri
  obtain ⟨D, sub, dconn, ⟨bi, bid, biadj, biu⟩, mid, ⟨bk, bkd, bkadj, bku⟩⟩ := tri
  refine ⟨σ ⟨i, hi⟩, σ ⟨j, hj⟩, σ ⟨k, hk⟩, D, sub, dconn,
    lt_of _ _ (mono ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr ij)),
    lt_of _ _ (mono ⟨j, hj⟩ ⟨k, hk⟩ (Fin.mk_lt_mk.mpr jk)), mid, ?_, ?_⟩
  · exact ExistsUnique.intro bi ⟨bid, biadj⟩ (fun b hb => biu b hb.1 hb.2)
  · exact ExistsUnique.intro bk ⟨bkd, bkadj⟩ (fun b hb => bku b hb.1 hb.2)

/-- lem:segment-separation (paper.tex 3066-3070) for an even-hole-free graph: from
`SegmentSeparation` (OrderedGoal 4082), whose half-open range `[s, t+1)` is the segment
`p s, …, p t`. -/
theorem segmentSeparation_global : Global.segmentSeparation := by
  intro V _ _ G _ J p n B s t ehf free _ pas st tn no
  have off := p1_off pas
  obtain ⟨path, bj, conn, offB⟩ := pas
  have noCover : ¬ SegmentCover G J B p (n + 1) s (t + 1) 16 := by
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
  obtain ⟨Y, yj, yc, split⟩ := p1_segSep ehf free J (Finset.Subset.refl _) p (n + 1) path B
    conn off s (t + 1) (by omega) (by omega) noCover
  refine ⟨Y, yj, yc, ?_⟩
  intro C piece
  rw [p1_sdiff_closed] at piece
  rcases split C piece with h | h
  · left
    intro i hi mem
    exact h i hi (p1_reaches mem)
  · right
    intro i ti inn mem
    exact h i (by omega) (by omega) (p1_reaches mem)

/-- paper.tex 3162-3167: existence, uniqueness and nesting of `β(X)`. No hypothesis on the
graph is needed. -/
theorem betaComponent_holds : Statement.betaComponent := by
  intro V _ _ G _ J F family
  have inside : ∀ X N, F N → Disjoint N X → N ⊆ J \ X := by
    intro X N fn dis z zn
    exact Finset.mem_sdiff.mpr
      ⟨(family.1 N fn).1 zn, fun zx => Finset.disjoint_left.mp dis zn zx⟩
  constructor
  · intro X nh
    obtain ⟨M, fm, mdis⟩ := p1_alive nh
    obtain ⟨d, hd⟩ := (family.1 M fm).2.1
    have piece := region_piece G (inside X M fm mdis hd)
    have sub := joined_region G (family.1 M fm).2 (inside X M fm mdis) hd
    refine ⟨_, ⟨piece, fun N fn dis =>
      held G family piece ⟨M, fm, sub⟩ fn (inside X N fn dis)⟩, ?_⟩
    rintro C' ⟨pc', all'⟩
    exact p1_piece_eq pc' piece (all' M fm mdis hd) (sub hd)
  · rintro X X' C C' sub nh ⟨pc, all⟩ ⟨pc', all'⟩
    obtain ⟨M, fm, mdis'⟩ := p1_alive nh
    have mdis : Disjoint M X := Finset.disjoint_of_subset_right sub mdis'
    obtain ⟨d, hd⟩ := (family.1 M fm).2.1
    refine p1_joined_in_piece pc pc'.2.1 ?_ (all' M fm mdis' hd) (all M fm mdis hd)
    intro z hz
    obtain ⟨zj, nz⟩ := Finset.mem_sdiff.mp (pc'.1 hz)
    exact Finset.mem_sdiff.mpr ⟨zj, fun h => nz (sub h)⟩

end EHFPaper
