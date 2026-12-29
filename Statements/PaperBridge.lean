import Statements.PaperDefs

/-!
# From hub-free graphs to the exclusion predicates of `OrderedGoal`

`OrderedGoal` proves the results of Sections 4 and 6 for vertex sets all of whose
vertices are covered. Coveredness is used there only to obtain the exclusion
predicates `NoSplitTriple`, `NoLoading` and `NoFourAt`. Here these predicates are
obtained from the hypothesis of the paper, hub-freeness, and the later links of
the chain are composed again under that hypothesis.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## Proper wheels from contacts on a hole -/

section Wheels

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Membership in the set of neighbors of `c` on the cycle `p 0, …, p (n-1)`. -/
theorem mem_rimNeighbors {p : ℕ → V} {n : ℕ} {c u : V} :
    u ∈ rimNeighbors G p n c ↔ (∃ i, i < n ∧ p i = u) ∧ G.Adj c u := by
  unfold rimNeighbors
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, hi, e⟩, adj⟩
    exact ⟨⟨i, Finset.mem_range.mp hi, e⟩, adj⟩
  · rintro ⟨⟨i, hi, e⟩, adj⟩
    exact ⟨⟨i, Finset.mem_range.mpr hi, e⟩, adj⟩

/-- Three pairwise distinct and pairwise nonadjacent vertices do not fit in a
three-element set that has an edge. -/
theorem stable_triple_no_edge {x y z u v w : V}
    (hu : u ∈ ({x, y, z} : Finset V)) (hv : v ∈ ({x, y, z} : Finset V))
    (hw : w ∈ ({x, y, z} : Finset V))
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (nuv : ¬ G.Adj u v) (nuw : ¬ G.Adj u w) (nvw : ¬ G.Adj v w)
    (xy : G.Adj x y) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;>
    first
      | exact uv rfl
      | exact uw rfl
      | exact vw rfl
      | exact nuv xy
      | exact nuv xy.symm
      | exact nuw xy
      | exact nuw xy.symm
      | exact nvw xy
      | exact nvw xy.symm

/-- A set with three pairwise distinct elements has at least three elements. -/
theorem three_le_card {S : Finset V} {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : 3 ≤ S.card := by
  have sub : ({u, v, w} : Finset V) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with e | e | e
    · rw [e]
      exact hu
    · rw [e]
      exact hv
    · rw [e]
      exact hw
  have size : ({u, v, w} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨u, v, w, uv, uw, vw, rfl⟩
  have le := Finset.card_le_card sub
  omega

/-- Sec. 2.2, paper.tex 624. A hole and a vertex off it with three pairwise nonadjacent
neighbors on it form a proper wheel. -/
theorem properWheel_of_stable_triple {J : Finset V} {p : ℕ → V} {n : ℕ} {c : V}
    (hole : Rim G J p n) (cj : c ∈ J) (off : ∀ i < n, c ≠ p i) {u v w : V}
    (hu : u ∈ rimNeighbors G p n c) (hv : v ∈ rimNeighbors G p n c)
    (hw : w ∈ rimNeighbors G p n c)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (nuv : ¬ G.Adj u v) (nuw : ¬ G.Adj u w) (nvw : ¬ G.Adj v w) :
    IsProperWheel G J p n c := by
  refine ⟨⟨hole, cj, off, three_le_card hu hv hw uv uw vw⟩, ?_, ?_⟩
  · rintro ⟨x, y, z, _, _, _, eq, xy, _, _⟩
    rw [eq] at hu hv hw
    exact stable_triple_no_edge hu hv hw uv uw vw nuv nuw nvw xy
  · rintro ⟨x, y, z, _, _, _, eq, xy, _, _⟩
    rw [eq] at hu hv hw
    exact stable_triple_no_edge hu hv hw uv uw vw nuv nuw nvw xy

/-- Sec. 2.2, paper.tex 624. A hole and a vertex off it with four neighbors on it form a
proper wheel. -/
theorem properWheel_of_four {J : Finset V} {p : ℕ → V} {n : ℕ} {c : V}
    (hole : Rim G J p n) (cj : c ∈ J) (off : ∀ i < n, c ≠ p i) {t u v w : V}
    (ht : t ∈ rimNeighbors G p n c) (hu : u ∈ rimNeighbors G p n c)
    (hv : v ∈ rimNeighbors G p n c) (hw : w ∈ rimNeighbors G p n c)
    (tu : t ≠ u) (tv : t ≠ v) (tw : t ≠ w) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    IsProperWheel G J p n c := by
  have rest : 3 ≤ ((rimNeighbors G p n c).erase t).card :=
    three_le_card (Finset.mem_erase.mpr ⟨Ne.symm tu, hu⟩)
      (Finset.mem_erase.mpr ⟨Ne.symm tv, hv⟩) (Finset.mem_erase.mpr ⟨Ne.symm tw, hw⟩) uv uw vw
  have drop := Finset.card_erase_of_mem ht
  have four : 4 ≤ (rimNeighbors G p n c).card := by omega
  refine ⟨⟨hole, cj, off, by omega⟩, ?_, ?_⟩
  · rintro ⟨x, y, z, _, _, _, eq, _, _, _⟩
    rw [eq] at four
    have small : ({x, y, z} : Finset V).card ≤ 3 := Finset.card_le_three
    omega
  · rintro ⟨x, y, z, _, _, _, eq, _, _, _⟩
    rw [eq] at four
    have small : ({x, y, z} : Finset V).card ≤ 3 := Finset.card_le_three
    omega

/-- Bridge 1 (OrderedGoal 6153). Let `G[J]` be hub-free and let two induced paths in `J`
have common ends and disjoint, anticomplete interiors. No vertex of `J` outside both paths
has two nonadjacent neighbors in one interior and a neighbor in the other: with the hole
formed by the two paths it would be the center of a proper wheel. Even-hole-freeness is not
used. -/
theorem noSplitTriple_of_hubFree {J : Finset V} (free : HubFree G J) : NoSplitTriple G J := by
  intro a b C D P Q far hp hq z zj offP offQ l r i lpos lr rn ipos iq zl zr zi
  have aj : a ∈ J := by
    have h := hp 0 (Nat.zero_le _)
    rw [P.first] at h
    exact h
  have bj : b ∈ J := by
    have h := hp P.n le_rfl
    rw [P.last] at h
    exact h
  have far' : Far G (C ∩ J) (D ∩ J) := fun c hc d hd =>
    far c (Finset.mem_inter.mp hc).1 d (Finset.mem_inter.mp hd).1
  obtain ⟨p, hole, fwd, bwd⟩ :
      ∃ p, Rim G J p (P.n + Q.n) ∧ (∀ t ≤ P.n, p t = P.p t) ∧
        (∀ t, 0 < t → t ≤ Q.n → p (P.n + Q.n - t) = Q.p t) :=
    glue_rim (W := J) (C := C ∩ J) (D := D ∩ J) aj bj Finset.inter_subset_right
      Finset.inter_subset_right far'
      ⟨P.n, P.p, P.long, P.first, P.last,
        fun t t0 tn => Finset.mem_inter.mpr ⟨P.inside t t0 tn, hp t tn.le⟩, P.pair⟩
      ⟨Q.n, Q.p, Q.long, Q.first, Q.last,
        fun t t0 tn => Finset.mem_inter.mpr ⟨Q.inside t t0 tn, hq t tn.le⟩, Q.pair⟩
  have plen := P.long
  have qlen := Q.long
  have off : ∀ t < P.n + Q.n, z ≠ p t := by
    intro t ht
    by_cases left : t ≤ P.n
    · rw [fwd t left]
      exact offP t left
    · have e := bwd (P.n + Q.n - t) (by omega) (by omega)
      rw [show P.n + Q.n - (P.n + Q.n - t) = t by omega] at e
      rw [e]
      exact offQ _ (by omega)
  have el : p l = P.p l := fwd l (by omega)
  have er : p r = P.p r := fwd r (by omega)
  have ei : p (P.n + Q.n - i) = Q.p i := bwd i ipos (by omega)
  have ml : p l ∈ rimNeighbors G p (P.n + Q.n) z :=
    mem_rimNeighbors.mpr ⟨⟨l, by omega, rfl⟩, by rw [el]; exact zl⟩
  have mr : p r ∈ rimNeighbors G p (P.n + Q.n) z :=
    mem_rimNeighbors.mpr ⟨⟨r, by omega, rfl⟩, by rw [er]; exact zr⟩
  have mi : p (P.n + Q.n - i) ∈ rimNeighbors G p (P.n + Q.n) z :=
    mem_rimNeighbors.mpr ⟨⟨P.n + Q.n - i, by omega, rfl⟩, by rw [ei]; exact zi⟩
  obtain ⟨dlr, alr⟩ := hole.pair l r (by omega) (by omega)
  obtain ⟨dli, ali⟩ := hole.pair l (P.n + Q.n - i) (by omega) (by omega)
  obtain ⟨dri, ari⟩ := hole.pair r (P.n + Q.n - i) (by omega) (by omega)
  have wheel : IsProperWheel G J p (P.n + Q.n) z :=
    properWheel_of_stable_triple hole zj off ml mr mi dlr dli dri
      (fun adj => by have h := alr.mp adj; omega)
      (fun adj => by have h := ali.mp adj; omega)
      (fun adj => by have h := ari.mp adj; omega)
  exact free z zj (Or.inl ⟨p, P.n + Q.n, wheel⟩)

/-- Bridge 2 (OrderedGoal 17506). In a hub-free induced subgraph `J`, a vertex `a` of `J`
has no two neighbors joined by two induced paths with disjoint, anticomplete interiors in
`J - a` that both contain a neighbor of `a`: `a` would have four neighbors on the hole formed
by the two paths.
Even-hole-freeness is not used. The hypothesis `a ∈ J` is needed (the center of a wheel of
`J` is a vertex of `J`); every use of `NoFourAt` in the chain has it. -/
theorem noFourAt_of_hubFree {J : Finset V} (free : HubFree G J) {a : V} (aj : a ∈ J) :
    NoFourAt G J a := by
  intro x xj y yj ax ay C cs D ds far P Q hi hj
  obtain ⟨i, ipos, ilt, ai⟩ := hi
  obtain ⟨j, jpos, jlt, aq⟩ := hj
  obtain ⟨p, hole, fwd, bwd⟩ :=
    glue_rim (W := J) xj yj (cs.trans (Finset.erase_subset _ _))
      (ds.trans (Finset.erase_subset _ _)) far P Q
  have plen := P.long
  have qlen := Q.long
  have off : ∀ t < P.n + Q.n, a ≠ p t := by
    intro t ht
    by_cases left : t ≤ P.n
    · rw [fwd t left]
      by_cases t0 : t = 0
      · rw [t0, P.first]
        exact ax.ne
      by_cases tn : t = P.n
      · rw [tn, P.last]
        exact ay.ne
      exact Ne.symm (Finset.mem_erase.mp (cs (P.inside t (by omega) (by omega)))).1
    · have e := bwd (P.n + Q.n - t) (by omega) (by omega)
      rw [show P.n + Q.n - (P.n + Q.n - t) = t by omega] at e
      rw [e]
      exact Ne.symm (Finset.mem_erase.mp (ds (Q.inside _ (by omega) (by omega)))).1
  have e0 : p 0 = x := (fwd 0 (Nat.zero_le _)).trans P.first
  have ei : p i = P.p i := fwd i (by omega)
  have en : p P.n = y := (fwd P.n le_rfl).trans P.last
  have ej : p (P.n + Q.n - j) = Q.p j := bwd j jpos (by omega)
  have m0 : p 0 ∈ rimNeighbors G p (P.n + Q.n) a :=
    mem_rimNeighbors.mpr ⟨⟨0, by omega, rfl⟩, by rw [e0]; exact ax⟩
  have mi : p i ∈ rimNeighbors G p (P.n + Q.n) a :=
    mem_rimNeighbors.mpr ⟨⟨i, by omega, rfl⟩, by rw [ei]; exact ai⟩
  have mn : p P.n ∈ rimNeighbors G p (P.n + Q.n) a :=
    mem_rimNeighbors.mpr ⟨⟨P.n, by omega, rfl⟩, by rw [en]; exact ay⟩
  have mj : p (P.n + Q.n - j) ∈ rimNeighbors G p (P.n + Q.n) a :=
    mem_rimNeighbors.mpr ⟨⟨P.n + Q.n - j, by omega, rfl⟩, by rw [ej]; exact aq⟩
  have wheel : IsProperWheel G J p (P.n + Q.n) a :=
    properWheel_of_four hole aj off m0 mi mn mj
      (hole.pair 0 i (by omega) (by omega)).1
      (hole.pair 0 P.n (by omega) (by omega)).1
      (hole.pair 0 (P.n + Q.n - j) (by omega) (by omega)).1
      (hole.pair i P.n (by omega) (by omega)).1
      (hole.pair i (P.n + Q.n - j) (by omega) (by omega)).1
      (hole.pair P.n (P.n + Q.n - j) (by omega) (by omega)).1
  exact free a aj (Or.inl ⟨p, P.n + Q.n, wheel⟩)

end Wheels

/-! ## Loaded pyramids from the loading data of `OrderedGoal` -/

section Loading

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Converse of `EHFHub.bridge` (CoveredHub 452). The data excluded by `NoLoading`
(OrderedGoal 10261) form a loaded pyramid of `J` with corner `s i`: the apex is `a`, the base
is `s i`, `P.p 1`, `f m`; the constituent path at `s i` is the edge `a (s i)`; the path `q₁` is
`a, P.p P.n, …, P.p 1`; the path `q₃` is `a, s k, f 0, …, f m`; the loading path is
`g 0, …, g d`. Even-hole-freeness is not used. -/
theorem loadedCorner_of_load {J D : Finset V} {a : V} {s : Fin 3 → V}
    (cfg : Starts G J D a s) {i j k : Fin 3} (named : Naming i j k)
    (P : Between G D (s i) (s j)) (long : 2 ≤ P.n) (miss : Missed (s k) P)
    {f : ℕ → V} {m : ℕ} (arm : GapArm G D (s k) P.p P.n 0 f m)
    {g : ℕ → V} {d : ℕ} (load : Load (s k) P f m g d) :
    EHFHub.LoadedCorner G J (s i) := by
  have dj : ∀ z ∈ D, z ∈ J ∧ z ≠ a ∧ ¬ G.Adj a z := by
    intro z hz
    obtain ⟨zj, h⟩ := (mem_remaining G).mp (cfg.outside.1 hz)
    exact ⟨zj, h a (Finset.mem_singleton_self a)⟩
  have ai : G.Adj a (s i) := (cfg.near i).2.1
  have ak : G.Adj a (s k) := (cfg.near k).2.1
  have pin : ∀ t, t ≤ P.n → P.p t ∈ insert (s i) (insert (s j) D) :=
    fun t ht => P.path.1 t (by omega)
  have pmid : ∀ t, 0 < t → t < P.n → P.p t ∈ D := by
    intro t t0 tn
    rcases Finset.mem_insert.mp (pin t tn.le) with e | h
    · exact absurd (e.trans P.first.symm) (Ne.symm (P.path.2 0 t t0 (by omega)).1)
    · rcases Finset.mem_insert.mp h with e | h
      · exact absurd (e.trans P.last.symm) (P.path.2 t P.n tn (by omega)).1
      · exact h
  have pJ : ∀ t, t ≤ P.n → P.p t ∈ J := by
    intro t ht
    rcases Finset.mem_insert.mp (pin t ht) with e | h
    · rw [e]
      exact (cfg.near i).1
    · rcases Finset.mem_insert.mp h with e | h
      · rw [e]
        exact (cfg.near j).1
      · exact (dj _ h).1
  have pa : ∀ t, t ≤ P.n → P.p t ≠ a := by
    intro t ht
    rcases Finset.mem_insert.mp (pin t ht) with e | h
    · rw [e]
      exact ai.ne'
    · rcases Finset.mem_insert.mp h with e | h
      · rw [e]
        exact (cfg.near j).2.1.ne'
      · exact (dj _ h).2.1
  have pk : ∀ t, t ≤ P.n → P.p t ≠ s k := by
    intro t ht
    rcases Finset.mem_insert.mp (pin t ht) with e | h
    · rw [e]
      exact (cfg.stable i k named.2.1).1
    · rcases Finset.mem_insert.mp h with e | h
      · rw [e]
        exact (cfg.stable j k named.2.2).1
      · intro e
        apply (dj _ h).2.2
        rw [e]
        exact ak
  have padj : ∀ t, 0 < t → t ≤ P.n → (G.Adj a (P.p t) ↔ t = P.n) := by
    intro t t0 ht
    by_cases tn : t = P.n
    · rw [tn, P.last]
      exact iff_of_true (cfg.near j).2.1 rfl
    · exact iff_of_false (dj _ (pmid t t0 (by omega))).2.2 tn
  have fD : ∀ t, t ≤ m → f t ∈ D := fun t ht => arm.path.1 t (by omega)
  have gD : ∀ t, t ≤ d → g t ∈ D := fun t ht => load.path.1 t (by omega)
  have fk : ∀ t, t ≤ m → f t ≠ s k := by
    intro t ht e
    apply (dj _ (fD t ht)).2.2
    rw [e]
    exact ak
  have gk : ∀ t, t ≤ d → g t ≠ s k := by
    intro t ht e
    apply (dj _ (gD t ht)).2.2
    rw [e]
    exact ak
  -- the path `q₁`
  have pathP : OnPath G J P.p (P.n + 1) := ⟨fun t ht => pJ t (by omega), P.path.2⟩
  have rev : OnPath G J (fun t => P.p (P.n - t)) P.n :=
    EHFHub.onPath_prefix (EHFHub.onPath_reverse pathP) (by omega)
  have path₁ : OnPath G J (EHFHub.lead a (fun t => P.p (P.n - t))) (P.n + 1) := by
    refine EHFHub.lead_path cfg.apex rev ?_
    intro t ht
    show P.p (P.n - t) ≠ a ∧ (G.Adj a (P.p (P.n - t)) ↔ t = 0)
    exact ⟨pa _ (by omega), (padj _ (by omega) (by omega)).trans (by omega)⟩
  -- the path `q₃`
  have pathF : OnPath G J f (m + 1) := ⟨fun t ht => (dj _ (arm.path.1 t ht)).1, arm.path.2⟩
  have inner : OnPath G J (EHFHub.lead (s k) f) (m + 1 + 1) := by
    refine EHFHub.lead_path (cfg.near k).1 pathF ?_
    intro t ht
    exact ⟨fk t (by omega), arm.first t (by omega)⟩
  have path₃ : OnPath G J (EHFHub.lead a (EHFHub.lead (s k) f)) (m + 1 + 1 + 1) := by
    refine EHFHub.lead_path cfg.apex inner ?_
    intro t ht
    rcases t with _ | t
    · show s k ≠ a ∧ (G.Adj a (s k) ↔ 0 = 0)
      exact ⟨ak.ne', iff_of_true ak rfl⟩
    · show f t ≠ a ∧ (G.Adj a (f t) ↔ t + 1 = 0)
      exact ⟨(dj _ (fD t (by omega))).2.1, iff_of_false (dj _ (fD t (by omega))).2.2 (by omega)⟩
  have off₁ : ∀ t ≤ P.n, s i ≠ EHFHub.lead a (fun t => P.p (P.n - t)) t ∧
      (G.Adj (s i) (EHFHub.lead a (fun t => P.p (P.n - t)) t) ↔ t = 0 ∨ t = P.n) := by
    intro t ht
    rcases t with _ | t
    · show s i ≠ a ∧ (G.Adj (s i) a ↔ 0 = 0 ∨ 0 = P.n)
      exact ⟨ai.ne', iff_of_true ai.symm (Or.inl rfl)⟩
    · show s i ≠ P.p (P.n - t) ∧ (G.Adj (s i) (P.p (P.n - t)) ↔ t + 1 = 0 ∨ t + 1 = P.n)
      obtain ⟨ne, edge⟩ := P.path.2 0 (P.n - t) (by omega) (by omega)
      rw [P.first] at ne edge
      exact ⟨ne, edge.trans (by omega)⟩
  have off₃ : ∀ t ≤ m + 1 + 1, s i ≠ EHFHub.lead a (EHFHub.lead (s k) f) t ∧
      (G.Adj (s i) (EHFHub.lead a (EHFHub.lead (s k) f) t) ↔ t = 0 ∨ t = m + 1 + 1) := by
    intro t ht
    rcases t with _ | _ | t
    · show s i ≠ a ∧ (G.Adj (s i) a ↔ 0 = 0 ∨ 0 = m + 1 + 1)
      exact ⟨ai.ne', iff_of_true ai.symm (Or.inl rfl)⟩
    · show s i ≠ s k ∧ (G.Adj (s i) (s k) ↔ 0 + 1 = 0 ∨ 0 + 1 = m + 1 + 1)
      exact ⟨(cfg.stable i k named.2.1).1,
        iff_of_false (cfg.stable i k named.2.1).2 (by omega)⟩
    · show s i ≠ f t ∧ (G.Adj (s i) (f t) ↔ t + 1 + 1 = 0 ∨ t + 1 + 1 = m + 1 + 1)
      have ne := arm.apart t (by omega) 0 (Nat.zero_le _)
      have edge := arm.contacts t (by omega) 0 (Nat.zero_le _)
      rw [P.first] at ne edge
      exact ⟨Ne.symm ne, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
  have apart : ∀ t, 1 ≤ t → t ≤ P.n → ∀ u, 1 ≤ u → u ≤ m + 1 + 1 →
      EHFHub.lead a (fun t => P.p (P.n - t)) t ≠ EHFHub.lead a (EHFHub.lead (s k) f) u ∧
      (G.Adj (EHFHub.lead a (fun t => P.p (P.n - t)) t)
          (EHFHub.lead a (EHFHub.lead (s k) f) u) ↔ t = P.n ∧ u = m + 1 + 1) := by
    intro t t1 tn u u1 un
    rcases t with _ | t
    · omega
    rcases u with _ | _ | u
    · omega
    · show P.p (P.n - t) ≠ s k ∧
        (G.Adj (P.p (P.n - t)) (s k) ↔ t + 1 = P.n ∧ 0 + 1 = m + 1 + 1)
      exact ⟨pk _ (by omega),
        iff_of_false (fun adj => miss (P.n - t) (by omega) adj.symm) (by omega)⟩
    · show P.p (P.n - t) ≠ f u ∧
        (G.Adj (P.p (P.n - t)) (f u) ↔ t + 1 = P.n ∧ u + 1 + 1 = m + 1 + 1)
      exact ⟨Ne.symm (arm.apart u (by omega) (P.n - t) (by omega)),
        (G.adj_comm _ _).trans
          ((arm.contacts u (by omega) (P.n - t) (by omega)).trans (by omega))⟩
  -- the loading path
  have pathG : OnPath G J g (d + 1) := ⟨fun t ht => (dj _ (load.path.1 t ht)).1, load.path.2⟩
  have fresh₁ : ∀ t ≤ d, ∀ u ≤ P.n, g t ≠ EHFHub.lead a (fun t => P.p (P.n - t)) u := by
    intro t ht u hu
    rcases u with _ | u
    · show g t ≠ a
      exact (dj _ (gD t ht)).2.1
    · show g t ≠ P.p (P.n - u)
      exact load.disjoint t ht (P.n - u) (by omega)
  have clear₃ : ∀ t ≤ d, ∀ u ≤ m + 1 + 1, g t ≠ EHFHub.lead a (EHFHub.lead (s k) f) u ∧
      ¬ G.Adj (g t) (EHFHub.lead a (EHFHub.lead (s k) f) u) := by
    intro t ht u hu
    rcases u with _ | _ | u
    · show g t ≠ a ∧ ¬ G.Adj (g t) a
      exact ⟨(dj _ (gD t ht)).2.1, fun adj => (dj _ (gD t ht)).2.2 adj.symm⟩
    · show g t ≠ s k ∧ ¬ G.Adj (g t) (s k)
      exact ⟨gk t ht, fun adj => load.offZ t ht adj.symm⟩
    · show g t ≠ f u ∧ ¬ G.Adj (g t) (f u)
      exact load.offF t ht u (by omega)
  have atCorner : ∀ t ≤ d, g t ≠ s i ∧ (G.Adj (s i) (g t) ↔ t = 0) := by
    intro t ht
    have ne := load.disjoint t ht 0 (Nat.zero_le _)
    rw [P.first] at ne
    exact ⟨ne, load.shortCorner t ht⟩
  have touch : ∃ u, 1 ≤ u ∧ u < P.n ∧
      G.Adj (g d) (EHFHub.lead a (fun t => P.p (P.n - t)) u) := by
    obtain ⟨u, lo, hi, adj⟩ := load.endTouch
    refine ⟨P.n - u + 1, by omega, by omega, ?_⟩
    show G.Adj (g d) (P.p (P.n - (P.n - u)))
    rw [show P.n - (P.n - u) = u by omega]
    exact adj
  have prior : ∀ t < d, ∀ u < P.n,
      ¬ G.Adj (g t) (EHFHub.lead a (fun t => P.p (P.n - t)) u) := by
    intro t ht u hu adj
    rcases u with _ | u
    · have edge : G.Adj (g t) a := adj
      exact (dj _ (gD t ht.le)).2.2 edge.symm
    · have edge : G.Adj (g t) (P.p (P.n - u)) := adj
      exact load.prior t ht (P.n - u) (by omega) (by omega) edge
  let S : EHFHub.ShortPyramid G J a (EHFHub.lead a (fun t => P.p (P.n - t)) P.n) (s i)
      (EHFHub.lead a (EHFHub.lead (s k) f) (m + 1 + 1)) :=
    { n₁ := P.n,
      q₁ := EHFHub.lead a (fun t => P.p (P.n - t)),
      n₃ := m + 1 + 1,
      q₃ := EHFHub.lead a (EHFHub.lead (s k) f),
      corner := (cfg.near i).1,
      path₁ := path₁,
      path₃ := path₃,
      first₁ := rfl,
      last₁ := rfl,
      first₃ := rfl,
      last₃ := rfl,
      long₁ := long,
      long₃ := by omega,
      off₁ := off₁,
      off₃ := off₃,
      apart := apart }
  have loads : EHFHub.Loads G S g d := ⟨pathG, fresh₁, clear₃, atCorner, touch, prior⟩
  exact ⟨a, _, _, S, g, d, loads⟩

/-- Bridge 3 (OrderedGoal 10261). A hub-free induced subgraph has no loading configuration:
its short corner `s i` would be a loaded pyramid corner. Even-hole-freeness is not used. -/
theorem noLoading_of_hubFree {J : Finset V} (free : HubFree G J) : NoLoading G J := by
  intro D a s cfg i j k named P long miss f m arm g d load
  exact free (s i) (cfg.near i).1
    (Or.inr (loadedCorner_of_load cfg named P long miss arm load))

end Loading

/-! ## Small equivalences between the notions of the paper and those of `OrderedGoal` -/

section Equivalences

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sec. 4.2, paper.tex 1224-1225. The two forms of "covered" agree: some component `C` of
`J - N_J[v]` has `N_J[C] = V(J) \ {v}` if and only if `J - N_J[v]` is nonempty and connected
and every neighbor of `v` in `J` has a neighbor in it. -/
theorem covered_iff_coveredIn (J : Finset V) (v : V) : Covered G J v ↔ CoveredIn G J v := by
  constructor
  · rintro ⟨vj, ne, conn, nbr⟩
    refine ⟨vj, J ∩ exterior G v, ⟨Finset.Subset.refl _, ⟨ne, conn⟩, fun _ _ w hw _ => hw⟩, ?_⟩
    ext z
    rw [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hz | hz)
      · obtain ⟨zj, ze⟩ := Finset.mem_inter.mp hz
        exact ⟨((mem_exterior G).mp ze).1, zj⟩
      · obtain ⟨zj, hn⟩ := Finset.mem_inter.mp hz
        obtain ⟨_, y, hy, yz⟩ := (mem_setNbhd G).mp hn
        refine ⟨?_, zj⟩
        intro e
        rw [e] at yz
        exact ((mem_exterior G).mp (Finset.mem_inter.mp hy).2).2 yz.symm
    · rintro ⟨zv, zj⟩
      by_cases adj : G.Adj v z
      · obtain ⟨t, ht, zt⟩ := nbr z zj adj
        refine Or.inr (Finset.mem_inter.mpr ⟨zj, (mem_setNbhd G).mpr ⟨?_, t, ht, zt.symm⟩⟩)
        intro hz
        exact ((mem_exterior G).mp (Finset.mem_inter.mp hz).2).2 adj
      · exact Or.inl (Finset.mem_inter.mpr ⟨zj, (mem_exterior G).mpr ⟨zv, adj⟩⟩)
  · rintro ⟨vj, C, piece, eq⟩
    have whole : J ∩ exterior G v = C := by
      refine Finset.Subset.antisymm ?_ piece.1
      intro z hz
      obtain ⟨zj, ze⟩ := Finset.mem_inter.mp hz
      have mem : z ∈ C ∪ rim G J C := by
        rw [eq]
        exact Finset.mem_erase.mpr ⟨((mem_exterior G).mp ze).1, zj⟩
      rcases Finset.mem_union.mp mem with h | h
      · exact h
      · obtain ⟨zc, y, hy, yz⟩ := (mem_setNbhd G).mp (Finset.mem_inter.mp h).2
        exact absurd (piece.2.2 y hy z hz yz) zc
    refine ⟨vj, ?_, ?_, ?_⟩
    · rw [whole]
      exact piece.2.1.1
    · rw [whole]
      exact piece.2.1.2
    · intro w wj adj
      have mem : w ∈ C ∪ rim G J C := by
        rw [eq]
        exact Finset.mem_erase.mpr ⟨adj.ne', wj⟩
      rcases Finset.mem_union.mp mem with h | h
      · exact absurd adj ((mem_exterior G).mp (Finset.mem_inter.mp (piece.1 h)).2).2
      · obtain ⟨_, y, hy, yw⟩ := (mem_setNbhd G).mp (Finset.mem_inter.mp h).2
        exact ⟨y, piece.1 hy, yw.symm⟩

/-- A nonempty vertex set with at most one component is connected. -/
theorem joined_of_unique_piece {S : Finset V} (ne : S.Nonempty)
    (unique : ∀ D₁ D₂, Piece G S D₁ → Piece G S D₂ → D₁ = D₂) : Joined G S := by
  obtain ⟨x, hx⟩ := ne
  have whole : region G S x = S := by
    refine Finset.Subset.antisymm (region_sub G S x) ?_
    intro w hw
    rw [unique _ _ (region_piece G hx) (region_piece G hw)]
    exact region_self G hw
  have conn := (region_piece G hx).2.1
  rw [whole] at conn
  exact conn

/-- The only component of a connected vertex set is the set itself. -/
theorem piece_eq_of_joined {S D : Finset V} (conn : Joined G S) (piece : Piece G S D) :
    D = S := by
  refine Finset.Subset.antisymm piece.1 ?_
  obtain ⟨u, hu⟩ := piece.2.1.1
  exact piece_absorbs piece (Finset.Subset.refl S) conn ⟨u, piece.1 hu, hu⟩

/-- Sec. 2.3, paper.tex 770-774. The paper's atoms (nonempty, no clique cutset) are exactly
the atoms of `OrderedGoal` (14646: connected, and connected after deleting any clique that
does not exhaust the set). -/
theorem isAtom_iff_atom (A : Finset V) : IsAtom G A ↔ Atom G A := by
  constructor
  · rintro ⟨ne, nocut⟩
    have unique : ∀ C, C ⊆ A → IsComplete G C →
        ∀ D₁ D₂, Piece G (A \ C) D₁ → Piece G (A \ C) D₂ → D₁ = D₂ := by
      intro C sub cl D₁ D₂ h₁ h₂
      by_contra diff
      exact nocut C ⟨sub, cl, D₁, D₂, h₁, h₂, diff⟩
    refine ⟨?_, fun C sub cl rest => joined_of_unique_piece rest (unique C sub cl)⟩
    have empty : IsComplete G (∅ : Finset V) :=
      fun u hu => absurd hu (Finset.notMem_empty u)
    have start : (A \ ∅).Nonempty := by
      rw [Finset.sdiff_empty]
      exact ne
    have conn := joined_of_unique_piece start (unique ∅ (Finset.empty_subset _) empty)
    rw [Finset.sdiff_empty] at conn
    exact conn
  · rintro ⟨conn, cut⟩
    refine ⟨conn.1, ?_⟩
    rintro C ⟨sub, cl, D₁, D₂, h₁, h₂, diff⟩
    have rest : (A \ C).Nonempty := by
      obtain ⟨u, hu⟩ := h₁.2.1.1
      exact ⟨u, h₁.1 hu⟩
    have whole := cut C sub cl rest
    exact diff ((piece_eq_of_joined whole h₁).trans (piece_eq_of_joined whole h₂).symm)

/-- Eq. (1), paper.tex 826-828. For the whole graph, the set `U(x,r)` of the main loop is the
set `touched` of `OrderedGoal` (1478). -/
theorem unionIn_univ (x r : V) : unionIn G Finset.univ x r = touched G x r := by
  have mem : ∀ v, v ∈ unionIn G Finset.univ x r ↔
      ∃ u ∈ exterior G x, G.Adj r u ∧ v ∈ region G (exterior G x) u := by
    intro v
    unfold unionIn
    rw [Finset.univ_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, found⟩
      obtain ⟨out, edge⟩ := Finset.mem_filter.mp hu
      exact ⟨u, out, edge, found⟩
    · rintro ⟨u, out, edge, found⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨out, edge⟩, found⟩
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨u, out, edge, found⟩ := (mem v).mp hv
    have piece := region_piece G out
    have dom := touched_domain G x r
    by_contra miss
    obtain ⟨a, _, ha, b, hb, outside, ab⟩ :=
      joined_exit G (D := touched G x r) piece.2.1
        ⟨u, region_self G out, dom.covers u out edge⟩ ⟨v, found, miss⟩
    exact outside (dom.closed a ha b (piece.1 hb) ab)
  · apply touched_least G
    constructor
    · intro v hv
      obtain ⟨u, _, _, found⟩ := (mem v).mp hv
      exact region_sub G _ u found
    · intro u out edge
      exact (mem u).mpr ⟨u, out, edge, region_self G out⟩
    · intro v hv w out vw
      obtain ⟨u, hu, edge, found⟩ := (mem v).mp hv
      exact (mem w).mpr ⟨u, hu, edge, region_step G found out vw⟩

/-- An induced subgraph of a graph with no induced four-cycle has none. -/
theorem noInducedFourCycle_mono {W J : Finset V} (sub : W ⊆ J)
    (free : NoInducedFourCycle G J) : NoInducedFourCycle G W := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, rest⟩
  exact free ⟨a, sub ha, b, sub hb, c, sub hc, d, sub hd, rest⟩

/-- An even-hole-free graph has no induced four-cycle. -/
theorem noInducedFourCycle_of_ehf (ehf : EvenHoleFree G) (J : Finset V) :
    NoInducedFourCycle G J := by
  rintro ⟨a, _, b, _, c, _, d, _, ac, bd, ab, bc, cd, da, nac, nbd⟩
  exact nbd (square_clique ehf ac nac bd ab bc.symm da.symm cd)

end Equivalences

/-! ## The family of cliques: `cliqueFamily` and `cliquePool` -/

section Pool

attribute [local instance] EHFAvoidance.poolDecidableComplete

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Adding a vertex complete to a clique gives a clique (the private lemma
`pool_insert_complete`, OrderedGoal 24117). -/
theorem insert_complete {v : V} {L : Finset V}
    (cl : IsComplete G L) (full : ∀ x ∈ L, G.Adj v x) : IsComplete G (insert v L) := by
  intro x hx y hy diff
  rcases Finset.mem_insert.mp hx with xv | hx <;> rcases Finset.mem_insert.mp hy with yv | hy
  · exact (diff (xv.trans yv.symm)).elim
  · rw [xv]
    exact full y hy
  · rw [yv]
    exact (full x hx).symm
  · exact cl x hx y hy diff

/-- For a list without repetition, every member of `cliquePool` (OrderedGoal 24098) is a
member of the family built by the literal rules (1)-(3) of Sec. 3.2. -/
theorem cliquePool_subset_family (xs : List V) (nodup : xs.Nodup) :
    cliquePool G xs ⊆ cliqueFamilyOfList G xs := by
  induction xs with
  | nil =>
    intro L hL
    rw [cliquePool] at hL
    rw [cliqueFamilyOfList]
    exact hL
  | cons v ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have dup : v ∉ ys.toFinset := fun h => fresh (List.mem_toFinset.mp h)
    intro L hL
    rw [cliquePool, if_neg dup] at hL
    rw [cliqueFamilyOfList]
    rcases Finset.mem_insert.mp hL with e | more
    · exact Finset.mem_insert.mpr (Or.inl e)
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_union.mp more with grown | seed
    · obtain ⟨K, hK, e⟩ := Finset.mem_image.mp grown
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨K, ih rest hK, e⟩)
    · unfold poolSeeds at seed
      obtain ⟨u, hu, e⟩ := Finset.mem_image.mp seed
      obtain ⟨uy, miss, _⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨uy, miss⟩, e⟩)

/-- If every member of the family built by rules (1)-(3) is a clique, the family is contained
in `cliquePool`. -/
theorem family_subset_cliquePool (xs : List V) (nodup : xs.Nodup)
    (all : ∀ L ∈ cliqueFamilyOfList G xs, IsComplete G L) :
    cliqueFamilyOfList G xs ⊆ cliquePool G xs := by
  induction xs with
  | nil =>
    intro L hL
    rw [cliqueFamilyOfList] at hL
    rw [cliquePool]
    exact hL
  | cons v ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have dup : v ∉ ys.toFinset := fun h => fresh (List.mem_toFinset.mp h)
    have older : ∀ L ∈ cliqueFamilyOfList G ys, IsComplete G L := by
      intro L hL
      have grown : poolGrow G v L ∈ cliqueFamilyOfList G (v :: ys) := by
        rw [cliqueFamilyOfList]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hL))
      apply complete_sub G (all _ grown)
      unfold poolGrow
      by_cases full : ∀ x ∈ L, G.Adj v x
      · rw [if_pos full]
        exact Finset.subset_insert _ _
      · rw [if_neg full]
    intro L hL
    have hL' := hL
    rw [cliqueFamilyOfList] at hL'
    rw [cliquePool, if_neg dup]
    rcases Finset.mem_insert.mp hL' with e | more
    · exact Finset.mem_insert.mpr (Or.inl e)
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_union.mp more with grown | seed
    · obtain ⟨K, hK, e⟩ := Finset.mem_image.mp grown
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨K, ih rest older hK, e⟩)
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.mp seed
      obtain ⟨uy, miss⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_union_right _ ?_
      unfold poolSeeds
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨uy, miss, ?_⟩, e⟩
      rw [e]
      exact all L hL

/-- Sec. 3.2, paper.tex 925-935, exact comparison. For a list without repetition, `cliquePool`
equals the family built by rules (1)-(3) if and only if every member of that family is a
clique (equivalently, every set produced by rule (2) is a clique). -/
theorem cliquePool_eq_family_iff (xs : List V) (nodup : xs.Nodup) :
    cliquePool G xs = cliqueFamilyOfList G xs ↔
      ∀ L ∈ cliqueFamilyOfList G xs, IsComplete G L := by
  constructor
  · intro eq L hL
    rw [← eq] at hL
    exact (cliquePool_valid G xs L hL).2
  · intro all
    exact Finset.Subset.antisymm (cliquePool_subset_family xs nodup)
      (family_subset_cliquePool xs nodup all)

/-- Sec. 3.2, paper.tex 925-935. If the vertices of the list induce no four-cycle, every member
of the family built by rules (1)-(3) is a clique of listed vertices. -/
theorem family_complete (xs : List V) (nodup : xs.Nodup)
    (free : NoInducedFourCycle G xs.toFinset) :
    ∀ L ∈ cliqueFamilyOfList G xs, L ⊆ xs.toFinset ∧ IsComplete G L := by
  induction xs with
  | nil =>
    intro L hL
    rw [cliqueFamilyOfList] at hL
    rw [Finset.mem_singleton.mp hL]
    exact ⟨Finset.empty_subset _, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  | cons v ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have dup : v ∉ ys.toFinset := fun h => fresh (List.mem_toFinset.mp h)
    have inc : ys.toFinset ⊆ (v :: ys).toFinset := by
      rw [List.toFinset_cons]
      exact Finset.subset_insert _ _
    have vmem : v ∈ (v :: ys).toFinset := by
      rw [List.toFinset_cons]
      exact Finset.mem_insert_self _ _
    have old := ih rest (noInducedFourCycle_mono inc free)
    intro L hL
    rw [cliqueFamilyOfList] at hL
    rcases Finset.mem_insert.mp hL with e | more
    · rw [e]
      exact ⟨Finset.empty_subset _, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    rcases Finset.mem_union.mp more with grown | seed
    · obtain ⟨K, hK, e⟩ := Finset.mem_image.mp grown
      obtain ⟨sub, cl⟩ := old K hK
      rw [← e]
      unfold poolGrow
      by_cases full : ∀ x ∈ K, G.Adj v x
      · rw [if_pos full]
        refine ⟨?_, insert_complete cl full⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with zv | zk
        · rw [zv]
          exact vmem
        · exact inc (sub zk)
      · rw [if_neg full]
        exact ⟨sub.trans inc, cl⟩
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.mp seed
      obtain ⟨uy, miss⟩ := Finset.mem_filter.mp hu
      rw [← e]
      unfold poolSeed
      constructor
      · intro z hz
        rcases Finset.mem_insert.mp hz with zv | zk
        · rw [zv]
          exact vmem
        · exact inc (Finset.mem_filter.mp zk).1
      · apply insert_complete
        · intro x hx y hy xy
          obtain ⟨xm, vx, ux⟩ := Finset.mem_filter.mp hx
          obtain ⟨ym, vy, uy'⟩ := Finset.mem_filter.mp hy
          by_contra gap
          have vu : v ≠ u := by
            intro eq
            apply dup
            rw [eq]
            exact uy
          exact free ⟨v, vmem, x, inc xm, u, inc uy, y, inc ym, vu, xy, vx, ux.symm, uy',
            vy.symm, miss, gap⟩
        · intro x hx
          exact (Finset.mem_filter.mp hx).2.1

/-- Sec. 3.2, paper.tex 925-935. For a list without repetition whose vertices induce no
four-cycle, `cliquePool` is the family built by rules (1)-(3). -/
theorem cliquePool_eq_family (xs : List V) (nodup : xs.Nodup)
    (free : NoInducedFourCycle G xs.toFinset) :
    cliquePool G xs = cliqueFamilyOfList G xs :=
  (cliquePool_eq_family_iff xs nodup).mpr (fun L hL => (family_complete xs nodup free L hL).2)

/-- Sec. 3.2, paper.tex 935. If `J` induces no four-cycle (the setting in which the paper
introduces the family), `𝒞(J)` is `cliquePool` of the vertices of `J` in increasing order of
their labels. -/
theorem cliqueFamily_eq_cliquePool (J : Finset V) (free : NoInducedFourCycle G J) :
    cliqueFamily G J = cliquePool G (J.sort (· ≤ ·)) := by
  unfold cliqueFamily
  refine (cliquePool_eq_family _ (J.sort_nodup (· ≤ ·)) ?_).symm
  rw [Finset.sort_toFinset]
  exact free

/-- Sec. 3.2, paper.tex 935. In an even-hole-free graph `𝒞(J)` is `cliquePool` of the vertices
of `J` in increasing order of their labels. -/
theorem cliqueFamily_eq_cliquePool_of_ehf (ehf : EvenHoleFree G) (J : Finset V) :
    cliqueFamily G J = cliquePool G (J.sort (· ≤ ·)) :=
  cliqueFamily_eq_cliquePool J (noInducedFourCycle_of_ehf ehf J)

end Pool

/-! ## The inputs of the chain under the hypothesis of the paper -/

section Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Hub-free form of `exclusions_on_subset` (OrderedGoal 12686): every induced subgraph of a
hub-free induced subgraph satisfies the two local exclusions. -/
theorem exclusions_of_hubFree {U : Finset V} (free : HubFree G U) :
    ∀ W ⊆ U, NoSplitTriple G W ∧ NoLoading G W :=
  fun W sub => ⟨noSplitTriple_of_hubFree (hubFree_mono G sub free),
    noLoading_of_hubFree (hubFree_mono G sub free)⟩

/-- Hub-free form of `four_on_covered_domain` (OrderedGoal 18850). -/
theorem fourAt_of_hubFree {U : Finset V} (free : HubFree G U) :
    ∀ J ⊆ U, ∀ a ∈ J, NoFourAt G J a :=
  fun J sub a aj => noFourAt_of_hubFree (hubFree_mono G sub free) aj

/-- Hub-free form of `local_hits_at_covered` (OrderedGoal 24022), the bramble statement of
Section 6 at one center: in an even-hole-free graph, a hub-free vertex set satisfies
`LocalHits` (OrderedGoal 3727). -/
theorem localHits_of_hubFree (ehf : EvenHoleFree G) {U : Finset V} (free : HubFree G U) :
    LocalHits G U :=
  local_hits_of_rims ehf (exclusions_of_hubFree free) (fourAt_of_hubFree free)

/-- Hub-free form of `label_choice` (OrderedGoal 12547): `LabelChoice` (OrderedGoal 7193). -/
theorem labelChoice_of_hubFree (ehf : EvenHoleFree G) {W : Finset V} (free : HubFree G W) :
    LabelChoice G W :=
  label_choice ehf (noSplitTriple_of_hubFree free) (noLoading_of_hubFree free)

/-- Hub-free form of the first half of `covered_inputs_ehf` (OrderedGoal 24728): in an
even-hole-free graph, a hub-free vertex set satisfies `CenterHits` (OrderedGoal 3721). -/
theorem centerHits_of_hubFree (ehf : EvenHoleFree G) {U : Finset V} (free : HubFree G U) :
    CenterHits G U := by
  have geometry : ∀ W ⊆ U, NoSplitTriple G W ∧ BridgeCut G W := by
    intro W sub
    have fw := hubFree_mono G sub free
    exact ⟨noSplitTriple_of_hubFree fw,
      bridge_cut_of_frames G
        (frames_of_shape G (labelChoice_of_hubFree ehf fw) (bridge_shape G W))⟩
  exact centers_of_split G (separation_of_anchors G ehf (anchors_of_bridge G ehf geometry))

/-- Hub-free form of `covered_inputs_ehf` (OrderedGoal 24728). -/
theorem inputs_of_hubFree (ehf : EvenHoleFree G) {U : Finset V} (free : HubFree G U) :
    CenterHits G U ∧ LocalHits G U :=
  ⟨centerHits_of_hubFree ehf free, localHits_of_hubFree ehf free⟩

/-- Hub-free form of `hits_713` (OrderedGoal 3819): every bramble of an induced subgraph of a
hub-free vertex set of an even-hole-free graph is hit by a set of independence number at most
713. -/
theorem hasHits_of_hubFree (ehf : EvenHoleFree G) {U : Finset V} (free : HubFree G U) :
    HasHits G U 713 :=
  hits_713 G (centerHits_of_hubFree ehf free) (localHits_of_hubFree ehf free)

/-- Hub-free form of `pool_hits` (OrderedGoal 24472): in an even-hole-free graph, if `J` lies
in a hub-free vertex set and every clique of `J` lies in a member of `P`, every bramble of `J`
is hit by the union of at most `K = 10074` members of `P`. -/
theorem pool_hits_of_hubFree (ehf : EvenHoleFree G) {U J : Finset V} {P : Finset (Finset V)}
    (free : HubFree G U) (ju : J ⊆ U)
    (covers : ∀ A ⊆ J, IsComplete G A → ∃ L ∈ P, A ⊆ L)
    {F : Finset V → Prop} (family : Bramble G J F) :
    ∃ T ⊆ P, T.card ≤ 10074 ∧ Hits F (T.biUnion id) :=
  pool_hits ehf (centerHits_of_hubFree ehf free) (localHits_of_hubFree ehf free) ju covers
    family

end Chain

/-! ## The search and the ordering under the hypothesis of the paper -/

section Search

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Hub-free form of `findSeparator_covered` (OrderedGoal 24699): for every set `B` with
`α(B) ≤ 2 · 10074 + 1`, the search succeeds on every list of vertices of a hub-free vertex set
of an even-hole-free graph. -/
theorem findSeparator_of_hubFree (ehf : EvenHoleFree G) {U : Finset V} (free : HubFree G U)
    (xs : List V) (sub : xs.toFinset ⊆ U) (B : Finset V)
    (bound : alpha G B ≤ 2 * 10074 + 1) :
    ∃ S, findSeparator G xs B 10074 = some S ∧ S ⊆ xs.toFinset ∧
      alpha G S ≤ 10074 ∧ Hits (Heavy G xs.toFinset B 10074) S :=
  findSeparator_covered G ehf (centerHits_of_hubFree ehf free)
    (localHits_of_hubFree ehf free) xs sub B bound

/-- `searchBlock_correct` (OrderedGoal 24802) with the two bramble inputs as hypotheses
instead of coveredness. -/
theorem searchBlock_of_hits (ehf : EvenHoleFree G) {U D : Finset V}
    (centers : CenterHits G U) (loc : LocalHits G U) (du : D ⊆ U) (conn : Joined G D)
    (small : alpha G (rim G U D) ≤ 2*10074+1) :
    ∃ T, searchBlock G U D = some T ∧ T ⊆ D ∧ T.Nonempty ∧ alpha G T ≤ 10074 ∧
      ∀ E, Piece G (D \ T) E → alpha G (rim G U E) ≤ 2*10074+1 := by
  let B := rim G U D
  let xs := (D ∪ B).sort (· ≤ ·)
  have eq : xs.toFinset = D ∪ B := Finset.sort_toFinset _ _
  have sub : xs.toFinset ⊆ U := by
    rw [eq]
    exact Finset.union_subset du Finset.inter_subset_left
  obtain ⟨S, found, _, size, hit⟩ := findSeparator_covered G ehf centers loc xs sub B small
  rw [eq] at hit
  refine ⟨retainBlock D S, ?_, retainBlock_correct G (by decide) conn size hit⟩
  change (findSeparator G xs B 10074).map (retainBlock D) = _
  exact congrArg (Option.map (retainBlock D)) found

/-- `live_step` (OrderedGoal 25095) with the two bramble inputs as hypotheses. -/
theorem live_step_of_hits (ehf : EvenHoleFree G) {U C R : Finset V}
    (centers : CenterHits G U) (loc : LocalHits G U) (live : LiveBlock G U C R) :
    alpha G (rim G U C) ≤ 30223 ∧
      ∃ v ∈ C, ∃ T, nextPivot G U C R = some (v,T) ∧
        ∀ D ∈ scanPieces G (C.erase v), LiveBlock G U D T := by
  constructor
  · obtain ⟨_, _, D, _, _, old, size, inc, _⟩ := live
    have width := alpha_cover G inc
    omega
  by_cases more : (C ∩ R).Nonempty
  · obtain ⟨vc, vr⟩ := Finset.mem_inter.mp ((C ∩ R).min'_mem more)
    refine ⟨_, vc, R, ?_, live_children G live vc vr⟩
    rw [nextPivot, dif_pos more]
  · have small := live_exhausted G live more
    obtain ⟨T, found, tc, ne, size, bound⟩ :=
      searchBlock_of_hits ehf centers loc live.1 live.2.1 small
    have fresh : LiveBlock G U C T :=
      ⟨live.1, live.2.1, C, live.1, Finset.Subset.refl _, small, size,
        Finset.subset_union_left, bound⟩
    have vt := T.min'_mem ne
    refine ⟨_, tc vt, T, ?_, live_children G fresh (tc vt) vt⟩
    rw [nextPivot, dif_neg more, found, Option.bind_some, dif_pos ne]

/-- `visitQueue_spec` (OrderedGoal 25214, private there) with the two bramble inputs as
hypotheses. -/
theorem visitQueue_of_hits (ehf : EvenHoleFree G) {U : Finset V}
    (centers : CenterHits G U) (loc : LocalHits G U) (k : ℕ) (S : Finset V)
    (pending : List (Finset V × Finset V)) (known : Finset V → Prop)
    (enough : S.card < k) (parts : Parts G (pending.map Prod.fst) S)
    (valid : ∀ q ∈ pending, LiveBlock G U q.1 q.2)
    (avail : ∀ C ∈ pending.map Prod.fst, known C) :
    ∃ seen, Layout G U known (visitQueue G U k pending) seen ∧
      (∀ C ∈ pending.map Prod.fst, seen C) ∧ (visitQueue G U k pending).length = S.card ∧
      (∀ b ∈ visitQueue G U k pending, alpha G (rim G U b.domain) ≤ 30223) ∧
      ∀ C, seen C → C ⊆ S := by
  induction k generalizing S pending known with
  | zero => omega
  | succ k ih =>
    cases pending with
    | nil =>
      change Parts G [] S at parts
      cases parts
      exact ⟨fun _ => False, Layout.nil known, by simp, by simp [visitQueue],
        by simp [visitQueue], by simp⟩
    | cons q tail =>
      obtain ⟨C,R⟩ := q
      change Parts G (C :: tail.map Prod.fst) S at parts
      change ∀ D ∈ C :: tail.map Prod.fst, known D at avail
      have live : LiveBlock G U C R := valid (C,R) List.mem_cons_self
      obtain ⟨width, v, hv, T, selected, good⟩ := live_step_of_hits ehf centers loc live
      let ds := scanPieces G (C.erase v)
      let next := queueWith ds T ++ tail
      have proj : next.map Prod.fst = ds ++ tail.map Prod.fst := by
        unfold next
        rw [List.map_append, queue_domains]
      have children : Parts G ds (C.erase v) := (scanPieces_spec G _).1
      have newValid : ∀ q ∈ next, LiveBlock G U q.1 q.2 := by
        intro z hz
        rcases List.mem_append.mp hz with new | old
        · obtain ⟨D, mem, rfl⟩ := List.mem_map.mp new
          exact good D mem
        · exact valid z (List.mem_cons_of_mem _ old)
      have newKnown : ∀ D ∈ next.map Prod.fst, D ∈ ds ∨ known D := by
        rw [proj]
        intro D hd
        exact (List.mem_append.mp hd).imp id (fun h => avail D (List.mem_cons_of_mem _ h))
      cases parts with
      | @cons _ X _ dis anti rest =>
        have inS : v ∈ C ∪ X := Finset.mem_union_left _ hv
        have cut : Parts G (next.map Prod.fst) ((C ∪ X).erase v) := by
          have out : v ∉ X := Finset.disjoint_left.mp dis hv
          rw [proj, Finset.erase_union_distrib, Finset.erase_eq_of_notMem out]
          refine queue_parts G children rest (dis.mono_left (Finset.erase_subset _ _)) ?_
          exact fun x hx y hy => anti x (Finset.mem_erase.mp hx).2 y hy
        have drop := Finset.card_erase_add_one inS
        obtain ⟨seen, layout, ready, len, ok, inside⟩ :=
          ih ((C ∪ X).erase v) next (fun D => D ∈ ds ∨ known D)
            (by omega) cut newValid newKnown
        rw [proj] at ready
        have fresh : ¬ seen C := fun h => Finset.notMem_erase v _ (inside C h hv)
        let b : Visit V := ⟨C, v, ds⟩
        have run : visitQueue G U (k+1) ((C,R) :: tail) = b :: visitQueue G U k next := by
          rw [visitQueue, selected]
          <;> rfl
        rw [run, List.map_cons]
        refine ⟨fun D => D = C ∨ seen D,
          Layout.cons (b := b) (known := known) (avail C List.mem_cons_self)
            live.1 hv children layout fresh
            (fun D h => ready D (List.mem_append.mpr (Or.inl h))), ?_, ?_, ?_, ?_⟩
        · intro D hd
          rcases List.mem_cons.mp hd with h | h
          · exact Or.inl h
          · exact Or.inr (ready D (List.mem_append.mpr (Or.inr h)))
        · rw [List.length_cons, len, drop]
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | h
          · exact width
          · exact ok a h
        · intro D hd
          rcases hd with rfl | h
          · exact Finset.subset_union_left
          · exact (inside D h).trans (Finset.erase_subset _ _)

/-- `visitOrder_spec` (OrderedGoal 25292) with the two bramble inputs as hypotheses. -/
theorem visitOrder_of_hits (ehf : EvenHoleFree G) {U : Finset V}
    (centers : CenterHits G U) (loc : LocalHits G U) :
    ∃ seen, Layout G U (fun C => C ∈ scanPieces G U) (visitOrder G U) seen ∧
      (∀ C ∈ scanPieces G U, C ⊆ U ∧ seen C) ∧ (visitOrder G U).length = U.card ∧
      ∀ b ∈ visitOrder G U, alpha G (rim G U b.domain) ≤ 30223 := by
  obtain ⟨parts, pieces⟩ := scanPieces_spec G U
  let pending := queueWith (scanPieces G U) ∅
  have proj : pending.map Prod.fst = scanPieces G U := queue_domains _ _
  have init : ∀ q ∈ pending, LiveBlock G U q.1 q.2 := by
    intro q hq
    obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hq
    exact live_root G (pieces C hc)
  obtain ⟨seen, layout, ready, len, width, _⟩ :=
    visitQueue_of_hits ehf centers loc (U.card+1) U pending (fun C => C ∈ scanPieces G U)
      (Nat.lt_succ_self _) (by rw [proj]; exact parts) init (by rw [proj]; exact fun _ h => h)
  rw [proj] at ready
  exact ⟨seen, layout, fun C h => ⟨(pieces C h).1, ready C h⟩, len, width⟩

/-- Hub-free form of `searchBlock_correct` (OrderedGoal 24802). -/
theorem searchBlock_of_hubFree (ehf : EvenHoleFree G) {U D : Finset V}
    (free : HubFree G U) (du : D ⊆ U) (conn : Joined G D)
    (small : alpha G (rim G U D) ≤ 2*10074+1) :
    ∃ T, searchBlock G U D = some T ∧ T ⊆ D ∧ T.Nonempty ∧ alpha G T ≤ 10074 ∧
      ∀ E, Piece G (D \ T) E → alpha G (rim G U E) ≤ 2*10074+1 :=
  searchBlock_of_hits ehf (centerHits_of_hubFree ehf free) (localHits_of_hubFree ehf free)
    du conn small

/-- Hub-free form of `visitOrder_spec` (OrderedGoal 25292), the ordering result of
Theorem 4.10: on a hub-free vertex set `U` of an even-hole-free graph the ordering procedure
visits every vertex of `U` once, in a valid layout, and every visited domain has a boundary of
independence number at most `L = 30223`. -/
theorem visitOrder_of_hubFree (ehf : EvenHoleFree G) {U : Finset V} (free : HubFree G U) :
    ∃ seen, Layout G U (fun C => C ∈ scanPieces G U) (visitOrder G U) seen ∧
      (∀ C ∈ scanPieces G U, C ⊆ U ∧ seen C) ∧ (visitOrder G U).length = U.card ∧
      ∀ b ∈ visitOrder G U, alpha G (rim G U b.domain) ≤ 30223 :=
  visitOrder_of_hits ehf (centerHits_of_hubFree ehf free) (localHits_of_hubFree ehf free)

end Search

end EHFPaper
