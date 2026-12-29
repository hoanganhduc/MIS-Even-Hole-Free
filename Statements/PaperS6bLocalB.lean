import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal

/-!
# Section 6.3, the graph `H_Z`: lem:localsupport, the trace bramble, lem:localnesting

The graph `supportGraph G J a Z` of `PaperSec6` agrees on `X = N_J(a)` with
`EHFAvoidance.torso G (D \ Z)` (OrderedGoal 16613). The statements are obtained from
`torso_trace`, `torso_bramble`, `complete_torso_atoms`, `unique_support`, `triple_lift` and
`nested_of_torsos`; literal chordality follows because the vertex set of a hole is an atom
that is not a clique.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section LocalB

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Connectedness passes to a graph with at least the same edges inside `X`. -/
theorem p2b_joined_congr {G₁ G₂ : SimpleGraph V} {X S : Finset V}
    (agree : ∀ u ∈ X, ∀ v ∈ X, G₁.Adj u v → G₂.Adj u v) (sub : S ⊆ X)
    (conn : Joined G₁ S) : Joined G₂ S := by
  refine ⟨conn.1, ?_⟩
  intro u hu v hv
  obtain ⟨L, g, first, last, inside, edges⟩ := conn.2 u hu v hv
  exact ⟨L, g, first, last, inside, fun k hk =>
    agree _ (sub (inside k (by omega))) _ (sub (inside (k + 1) (by omega))) (edges k hk)⟩

/-- A bramble of `X` stays a bramble in a graph with at least the same edges inside `X`. -/
theorem p2b_bramble_congr {G₁ G₂ : SimpleGraph V} {X : Finset V} {F : Finset V → Prop}
    (agree : ∀ u ∈ X, ∀ v ∈ X, G₁.Adj u v → G₂.Adj u v)
    (fam : Bramble G₁ X F) : Bramble G₂ X F := by
  refine ⟨fun T ft => ⟨(fam.1 T ft).1, p2b_joined_congr agree (fam.1 T ft).1 (fam.1 T ft).2⟩, ?_⟩
  intro T ft U fu dis anti
  apply fam.2 T ft U fu dis
  intro u hu v hv edge
  exact anti u hu v hv (agree u ((fam.1 T ft).1 hu) v ((fam.1 U fu).1 hv) edge)

/-- A hole of `X` is a hole in every graph with the same edges inside `X`. -/
theorem p2b_rim_congr {G₁ G₂ : SimpleGraph V} {X : Finset V}
    (agree : ∀ u ∈ X, ∀ v ∈ X, (G₁.Adj u v ↔ G₂.Adj u v)) {p : ℕ → V} {n : ℕ}
    (hole : Rim G₁ X p n) : Rim G₂ X p n :=
  ⟨hole.long, hole.inside, fun i j ij jn =>
    ⟨(hole.pair i j ij jn).1,
      (agree _ (hole.inside i (by omega)) _ (hole.inside j jn)).symm.trans
        (hole.pair i j ij jn).2⟩⟩

/-- A walk along increasing positions of a hole. -/
theorem p2b_rim_forward {T : SimpleGraph V} {W : Finset V} {p : ℕ → V} {n : ℕ}
    (hole : Rim T W p n) {i j : ℕ} (ij : i ≤ j) (jn : j < n) {P : V → Prop}
    (keep : ∀ k, i ≤ k → k ≤ j → P (p k)) : Reach T P (p i) (p j) := by
  refine ⟨j - i, fun k => p (i + k), rfl, ?_, ?_, ?_⟩
  · exact congrArg p (show i + (j - i) = j by omega)
  · intro k hk
    exact keep (i + k) (by omega) (by omega)
  · intro k hk
    exact (hole.pair (i + k) (i + (k + 1)) (by omega) (by omega)).2.mpr (Or.inl (by omega))

/-- If every atom inside `X` is a clique, then `X` contains no hole: the vertex set of a hole
is an atom and is not a clique. -/
theorem p2b_no_rim {T : SimpleGraph V} {X : Finset V} (atoms : CompleteAtoms T X)
    {p : ℕ → V} {n : ℕ} (hole : Rim T X p n) : False := by
  classical
  have long := hole.long
  obtain ⟨A, hA⟩ : ∃ A : Finset V, ∀ x, x ∈ A ↔ ∃ j, j < n ∧ p j = x :=
    ⟨(Finset.range n).image p, fun x => by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, e⟩
        exact ⟨j, Finset.mem_range.mp hj, e⟩
      · rintro ⟨j, hj, e⟩
        exact ⟨j, Finset.mem_range.mpr hj, e⟩⟩
  have memA : ∀ k, k < n → p k ∈ A := fun k hk => (hA _).mpr ⟨k, hk, rfl⟩
  have arc : ∀ C : Finset V, IsComplete T C → ∀ i j, i ≤ j → j < n → p i ∉ C → p j ∉ C →
      Reach T (fun z => z ∈ A \ C) (p i) (p j) := by
    intro C cl i j ij jn hi hj
    by_cases inner : ∀ k, i ≤ k → k ≤ j → p k ∉ C
    · exact p2b_rim_forward hole ij jn
        (fun k ik kj => Finset.mem_sdiff.mpr ⟨memA k (by omega), inner k ik kj⟩)
    · have ex : ∃ k, i ≤ k ∧ k ≤ j ∧ p k ∈ C := by
        by_contra no
        apply inner
        intro k ik kj kc
        exact no ⟨k, ik, kj, kc⟩
      obtain ⟨k, ik, kj, kc⟩ := ex
      have ki : k ≠ i := by
        intro e
        rw [e] at kc
        exact hi kc
      have kj' : k ≠ j := by
        intro e
        rw [e] at kc
        exact hj kc
      have outer : ∀ l, l < n → (l ≤ i ∨ j ≤ l) → p l ∉ C := by
        intro l ln side lc
        by_cases li : l = i
        · rw [li] at lc
          exact hi lc
        by_cases lj : l = j
        · rw [lj] at lc
          exact hj lc
        have kn : k < n := by omega
        have kl : k ≠ l := by omega
        have ne : p k ≠ p l := hole.distinct kn ln kl
        have adj := (hole.adj kn ln).mp (cl (p k) kc (p l) lc ne)
        omega
      have keep : ∀ l, l < n → (l ≤ i ∨ j ≤ l) → p l ∈ A \ C :=
        fun l ln side => Finset.mem_sdiff.mpr ⟨memA l ln, outer l ln side⟩
      have r1 : Reach T (fun z => z ∈ A \ C) (p 0) (p i) :=
        p2b_rim_forward hole (Nat.zero_le i) (by omega)
          (fun l _ li => keep l (by omega) (Or.inl li))
      have r2 : Reach T (fun z => z ∈ A \ C) (p j) (p (n - 1)) :=
        p2b_rim_forward hole (by omega) (by omega)
          (fun l jl ln => keep l (by omega) (Or.inr jl))
      have edge : T.Adj (p 0) (p (n - 1)) :=
        (hole.pair 0 (n - 1) (by omega) (by omega)).2.mpr (Or.inr ⟨rfl, by omega⟩)
      have last : p (n - 1) ∈ A \ C := keep (n - 1) (by omega) (Or.inr (by omega))
      have r3 : Reach T (fun z => z ∈ A \ C) (p i) (p (n - 1)) :=
        reach_step T (fun z => z ∈ A \ C) (walk_reverse T r1) last edge
      exact walk_join T r3 (walk_reverse T r2)
  have key : ∀ C : Finset V, IsComplete T C → (A \ C).Nonempty → Joined T (A \ C) := by
    intro C cl ne
    refine ⟨ne, ?_⟩
    intro u hu v hv
    obtain ⟨ua, uc⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨va, vc⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨i, hi, eu⟩ := (hA u).mp ua
    obtain ⟨j, hj, ev⟩ := (hA v).mp va
    rw [← eu] at uc
    rw [← ev] at vc
    rw [← eu, ← ev]
    rcases Nat.le_total i j with ij | ji
    · exact arc C cl i j ij hj uc vc
    · exact walk_reverse T (arc C cl j i ji hi vc uc)
  have subX : A ⊆ X := by
    intro x hx
    obtain ⟨j, hj, e⟩ := (hA x).mp hx
    rw [← e]
    exact hole.inside j hj
  have whole : Joined T A := by
    have h := key ∅ (by simp [IsComplete])
      ⟨p 0, by rw [Finset.sdiff_empty]; exact memA 0 (by omega)⟩
    rwa [Finset.sdiff_empty] at h
  have complete : IsComplete T A := atoms A subX ⟨whole, fun C _ cl ne => key C cl ne⟩
  have ne : p 0 ≠ p 2 := (hole.pair 0 2 (by omega) (by omega)).1
  have adj := (hole.pair 0 2 (by omega) (by omega)).2.mp
    (complete (p 0) (memA 0 (by omega)) (p 2) (memA 2 (by omega)) ne)
  omega

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Membership in `X = N_J(a)`. -/
theorem p2b_mem_X {J : Finset V} {a x : V} : x ∈ nbhdIn G J a ↔ x ∈ J ∧ G.Adj a x := by
  unfold nbhdIn
  rw [Finset.mem_inter, mem_nbhd G]

/-- The paper's `D = J - N[a]` is `remaining G J {a}`. -/
theorem p2b_outside_eq (J : Finset V) (a : V) : outsideIn G J a = remaining G J {a} := by
  ext u
  constructor
  · intro h
    obtain ⟨uj, ue⟩ := Finset.mem_inter.mp h
    obtain ⟨ne, na⟩ := (mem_exterior G).mp ue
    refine (mem_remaining G).mpr ⟨uj, ?_⟩
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact ⟨ne, na⟩
  · intro h
    obtain ⟨uj, off⟩ := (mem_remaining G).mp h
    exact Finset.mem_inter.mpr
      ⟨uj, (mem_exterior G).mpr (off a (Finset.mem_singleton_self _))⟩

/-- For a vertex of `X` and a component `C` of `J[D \ Z]`: lying in `N_J(C)` is having a
neighbor in `C`. -/
theorem p2b_rim_iff {J Z C : Finset V} {a x : V} (hx : x ∈ nbhdIn G J a)
    (part : Piece G (outsideIn G J a \ Z) C) : x ∈ rim G J C ↔ TouchTail G x C := by
  obtain ⟨xj, ax⟩ := p2b_mem_X.mp hx
  have out : x ∉ C := fun h =>
    ((mem_exterior G).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (part.1 h)).1).2).2 ax
  constructor
  · intro h
    have h' : x ∈ J ∩ setNbhd G C := h
    obtain ⟨z, hz, zx⟩ := ((mem_setNbhd G).mp (Finset.mem_inter.mp h').2).2
    exact ⟨z, hz, zx.symm⟩
  · rintro ⟨u, hu, xu⟩
    have h' : x ∈ J ∩ setNbhd G C :=
      Finset.mem_inter.mpr ⟨xj, (mem_setNbhd G).mpr ⟨out, u, hu, xu.symm⟩⟩
    exact h'

/-- `H_Z` has the edges of the torso of `D \ Z` that lie inside `X`. -/
theorem p2b_support_adj {J Z : Finset V} {a x y : V} :
    (supportGraph G J a Z).Adj x y ↔
      x ∈ nbhdIn G J a ∧ y ∈ nbhdIn G J a ∧ (torso G (outsideIn G J a \ Z)).Adj x y := by
  unfold supportGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨ne, ⟨hx, hy, h⟩ | ⟨hy, hx, h⟩⟩
    · refine ⟨hx, hy, ne, ?_⟩
      rcases h with e | ⟨C, part, cx, cy⟩
      · exact Or.inl e
      · exact Or.inr ⟨C, part, (p2b_rim_iff hx part).mp cx, (p2b_rim_iff hy part).mp cy⟩
    · refine ⟨hx, hy, ne, ?_⟩
      rcases h with e | ⟨C, part, cy, cx⟩
      · exact Or.inl e.symm
      · exact Or.inr ⟨C, part, (p2b_rim_iff hx part).mp cx, (p2b_rim_iff hy part).mp cy⟩
  · rintro ⟨hx, hy, ne, h⟩
    refine ⟨ne, Or.inl ⟨hx, hy, ?_⟩⟩
    rcases h with e | ⟨C, part, cx, cy⟩
    · exact Or.inl e
    · exact Or.inr ⟨C, part, (p2b_rim_iff hx part).mpr cx, (p2b_rim_iff hy part).mpr cy⟩

/-- Membership in the family `𝒵` gives `Evades` (OrderedGoal 16518). -/
theorem p2b_evades {J Z : Finset V} {a : V} {F : Finset V → Prop}
    (inz : InZFamily G J a F Z) : Evades G J a F Z := by
  intro Q qj small adj
  have qx : Q ⊆ nbhdIn G J a := fun z hz => p2b_mem_X.mpr ⟨qj hz, adj z hz⟩
  have nohit := inz.2 Q qx small
  by_contra stop
  apply nohit
  rintro P ⟨T, ft, tz, rfl⟩
  by_contra miss
  apply stop
  refine ⟨T, ft, tz, Finset.disjoint_left.mpr ?_⟩
  intro z zt zq
  exact miss ⟨z, Finset.mem_inter.mpr ⟨zt, qx zq⟩, zq⟩

end LocalB

/-- lem:localsupport (paper.tex 3453-3456) for an even-hole-free whole graph. -/
theorem localsupport_global : Global.localsupport := by
  unfold Global.localsupport
  intro V _ _ G _ J a ehf hyp Z zd
  obtain ⟨free, _, aj⟩ := hyp
  have hD := p2b_outside_eq (G := G) J a
  have sub : outsideIn G J a \ Z ⊆ remaining G J {a} := by
    intro u hu
    rw [← hD]
    exact (Finset.mem_sdiff.mp hu).1
  have wheel := noSplitTriple_of_hubFree free
  have adjIff : ∀ u ∈ nbhdIn G J a, ∀ v ∈ nbhdIn G J a,
      ((supportGraph G J a Z).Adj u v ↔ (torso G (outsideIn G J a \ Z)).Adj u v) :=
    fun u hu v hv =>
      ⟨fun h => (p2b_support_adj.mp h).2.2, fun h => p2b_support_adj.mpr ⟨hu, hv, h⟩⟩
  constructor
  · intro p n hole
    have atoms : CompleteAtoms (torso G (outsideIn G J a \ Z)) (nbhdIn G J a) :=
      complete_torso_atoms (noFourAt_of_hubFree free aj) sub
    exact p2b_no_rim atoms (p2b_rim_congr adjIff hole)
  · intro M mx cl large
    have clT : IsComplete (torso G (outsideIn G J a \ Z)) M :=
      fun u hu v hv ne => (adjIff u (mx hu) v (mx hv)).mp (cl u hu v hv ne)
    have mx' : M ⊆ J ∩ nbhd G a := mx
    have big : 2 < alpha G M := by omega
    obtain ⟨C, support, unique⟩ := unique_support ehf wheel aj sub M mx' clT big
    refine ⟨C, support.1, ?_⟩
    intro I im card stable
    have touch : ∀ C', Piece G (outsideIn G J a \ Z) C' →
        (I ⊆ rim G J C' ↔ ∀ x ∈ I, TouchTail G x C') := by
      intro C' part
      constructor
      · intro h x hx
        exact (p2b_rim_iff (mx (im hx)) part).mp (h hx)
      · intro h x hx
        exact (p2b_rim_iff (mx (im hx)) part).mpr (h x hx)
    obtain ⟨C₁, part₁, all₁⟩ :=
      triple_lift ehf wheel aj sub (im.trans mx') (complete_sub _ clT im) card stable
    have eq₁ : C₁ = C := unique C₁ ⟨part₁, I, im, card, stable, all₁⟩
    constructor
    · rw [← eq₁]
      exact (touch C₁ part₁).mpr all₁
    · intro C' part' h
      exact unique C' ⟨part', I, im, card, stable, (touch C' part').mp h⟩

/-- paper.tex 3534-3539: traces are connected in `H_Z` and `𝓕_Z` is a bramble of `H_Z`. The
even-hole-freeness of the whole graph is not needed. -/
theorem traceBramble_holds : Statement.traceBramble := by
  unfold Statement.traceBramble
  intro V _ _ G _ J a hyp F family live meet Z zd
  have near : ∀ T, F T → ∃ z ∈ T, G.Adj a z := by
    intro T ft
    obtain ⟨z, hz⟩ := meet T ft
    obtain ⟨zt, zx⟩ := Finset.mem_inter.mp hz
    exact ⟨z, zt, (p2b_mem_X.mp zx).2⟩
  have avoid : Disjoint (nbhdIn G J a) (outsideIn G J a \ Z) := by
    refine Finset.disjoint_left.mpr ?_
    intro u ux ub
    exact ((mem_exterior G).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ub).1).2).2
      (p2b_mem_X.mp ux).2
  have cover : ∀ T : Finset V, T ⊆ J.erase a → Disjoint T Z →
      T ⊆ nbhdIn G J a ∪ (outsideIn G J a \ Z) := by
    intro T tj dis u hu
    obtain ⟨ne, uj⟩ := Finset.mem_erase.mp (tj hu)
    by_cases edge : G.Adj a u
    · exact Finset.mem_union_left _ (p2b_mem_X.mpr ⟨uj, edge⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨uj, (mem_exterior G).mpr ⟨ne, edge⟩⟩,
          fun uz => Finset.disjoint_left.mp dis hu uz⟩)
  have agree : ∀ u ∈ nbhdIn G J a, ∀ v ∈ nbhdIn G J a,
      (torso G (outsideIn G J a \ Z)).Adj u v → (supportGraph G J a Z).Adj u v :=
    fun u hu v hv h => p2b_support_adj.mpr ⟨hu, hv, h⟩
  constructor
  · intro S sj conn dis meetS
    exact p2b_joined_congr agree Finset.inter_subset_right
      (torso_trace avoid conn (cover S sj dis) meetS)
  · have fam : Bramble (torso G (outsideIn G J a \ Z)) (nbhdIn G J a)
        (Projected F (nbhdIn G J a) Z) :=
      torso_bramble family near avoid (fun T ft tz => cover T (family.1 T ft).1 tz) rfl
    exact p2b_bramble_congr agree fam

/-- `Global.traceBramble` follows from the unconditional statement. -/
theorem traceBramble_global : Global.traceBramble := by
  unfold Global.traceBramble
  intro V _ _ G _ J a _ hyp
  exact traceBramble_holds G J a hyp

/-- lem:localnesting (paper.tex 3523-3525) for an even-hole-free whole graph. -/
theorem localnesting_global : Global.localnesting := by
  unfold Global.localnesting
  intro V _ _ G _ J a ehf hyp F family live meet
  obtain ⟨free, _, aj⟩ := hyp
  have hD := p2b_outside_eq (G := G) J a
  have near : ∀ T, F T → ∃ z ∈ T, G.Adj a z := by
    intro T ft
    obtain ⟨z, hz⟩ := meet T ft
    obtain ⟨zt, zx⟩ := Finset.mem_inter.mp hz
    exact ⟨z, zt, (p2b_mem_X.mp zx).2⟩
  have cond : TorsoConditions G J a := fun B sub =>
    ⟨complete_torso_atoms (noFourAt_of_hubFree free aj) sub,
      unique_support ehf (noSplitTriple_of_hubFree free) aj sub⟩
  obtain ⟨C, part, smaller⟩ := nested_of_torsos cond family near
  refine ⟨C, ?_, ?_⟩
  · intro Z inz
    have zr : Z ⊆ remaining G J {a} := by
      rw [← hD]
      exact inz.1
    have piece := part Z zr (p2b_evades inz)
    have goal : Piece G (outsideIn G J a \ Z) (C Z) := by
      rw [hD]
      exact piece
    exact goal
  · intro Z Z' inz inz' sub
    have zr : Z ⊆ remaining G J {a} := by
      rw [← hD]
      exact inz.1
    exact smaller Z' Z sub zr (p2b_evades inz)

end EHFPaper
