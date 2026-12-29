import Statements.PaperSec6
import Statements.PaperBridge

/-!
# Encoding bridge for Section 6.1

Relates the hypotheses of lem:route-naming in the form of `PaperSec6` (`NamingHyp`,
`IsNeighborOrdering`, `routeW`, `IsArmAt`, `SeesPath`) to the form used by `OrderedGoal`
(`Starts`, `Between`, `GapArm`, `Missed`, `Rooted`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section Enc

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The same route on an equal vertex set. -/
def castRoute {W W' : Finset V} {x y : V} (h : W = W') (P : Route G W x y) : Route G W' x y :=
  ⟨P.n, P.p, h ▸ P.path, P.first, P.last⟩

@[simp] theorem castRoute_n {W W' : Finset V} {x y : V} (h : W = W') (P : Route G W x y) :
    (castRoute h P).n = P.n := rfl

@[simp] theorem castRoute_p {W W' : Finset V} {x y : V} (h : W = W') (P : Route G W x y) :
    (castRoute h P).p = P.p := rfl

/-- Membership in `N_H(a)`. -/
theorem enc_mem_nbhdIn {H : Finset V} {a u : V} : u ∈ nbhdIn G H a ↔ u ∈ H ∧ G.Adj a u := by
  unfold nbhdIn
  rw [Finset.mem_inter, mem_nbhd G]

/-- Membership in `H - N_H[a]`. -/
theorem enc_mem_outsideIn {H : Finset V} {a u : V} :
    u ∈ outsideIn G H a ↔ u ∈ H ∧ u ≠ a ∧ ¬ G.Adj a u := by
  show u ∈ H ∩ exterior G a ↔ _
  rw [Finset.mem_inter, mem_exterior G]

/-- The paper's `D = H - N[a]` is `remaining G H {a}`. -/
theorem outsideIn_eq_remaining (H : Finset V) (a : V) :
    outsideIn G H a = remaining G H {a} := by
  ext u
  rw [enc_mem_outsideIn, mem_remaining G]
  constructor
  · rintro ⟨hu, ne, nadj⟩
    refine ⟨hu, ?_⟩
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact ⟨ne, nadj⟩
  · rintro ⟨hu, all⟩
    exact ⟨hu, all a (Finset.mem_singleton_self a)⟩

/-- Membership facts of an ordering: the three vertices are in `H`, adjacent to `a`, distinct
from `a`. -/
theorem ordering_mem {H : Finset V} {a x y z : V} (ord : IsNeighborOrdering G H a x y z) :
    (x ∈ H ∧ G.Adj a x) ∧ (y ∈ H ∧ G.Adj a y) ∧ (z ∈ H ∧ G.Adj a z) := by
  have hx : x ∈ nbhdIn G H a := by
    rw [ord.1]
    exact Finset.mem_insert_self _ _
  have hy : y ∈ nbhdIn G H a := by
    rw [ord.1]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hz : z ∈ nbhdIn G H a := by
    rw [ord.1]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ⟨enc_mem_nbhdIn.mp hx, enc_mem_nbhdIn.mp hy, enc_mem_nbhdIn.mp hz⟩

/-- Every vertex of `H` other than `a` is one of `x, y, z` or lies in `D`. -/
theorem ordering_cases {H : Finset V} {a x y z : V} (ord : IsNeighborOrdering G H a x y z)
    {u : V} (hu : u ∈ H) : u = a ∨ u = x ∨ u = y ∨ u = z ∨ u ∈ outsideIn G H a := by
  by_cases ua : u = a
  · exact Or.inl ua
  by_cases adj : G.Adj a u
  · have mem : u ∈ nbhdIn G H a := enc_mem_nbhdIn.mpr ⟨hu, adj⟩
    rw [ord.1] at mem
    rcases Finset.mem_insert.mp mem with h | mem
    · exact Or.inr (Or.inl h)
    rcases Finset.mem_insert.mp mem with h | mem
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp mem))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (enc_mem_outsideIn.mpr ⟨hu, ua, adj⟩))))

theorem ordering_swap_yz {H : Finset V} {a x y z : V} (ord : IsNeighborOrdering G H a x y z) :
    IsNeighborOrdering G H a x z y := by
  obtain ⟨eq, xy, xz, yz⟩ := ord
  refine And.intro ?_ ⟨xz, xy, yz.symm⟩
  rw [eq]
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem ordering_swap_xy {H : Finset V} {a x y z : V} (ord : IsNeighborOrdering G H a x y z) :
    IsNeighborOrdering G H a y x z := by
  obtain ⟨eq, xy, xz, yz⟩ := ord
  refine And.intro ?_ ⟨xy.symm, yz, xz⟩
  rw [eq]
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Under the hypotheses of lem:route-naming an ordering exists. -/
theorem exists_ordering {H : Finset V} {a : V} (hyp : NamingHyp G H a) :
    ∃ x y z, IsNeighborOrdering G H a x y z := by
  obtain ⟨hub, ehfOn, aH, card, indep, conn, nbrs⟩ := hyp
  obtain ⟨x, y, z, xy, xz, yz, eq⟩ := Finset.card_eq_three.mp card
  exact ⟨x, y, z, And.intro eq ⟨xy, xz, yz⟩⟩

/-- The three neighbors are pairwise nonadjacent. -/
theorem ordering_stable {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) : ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  obtain ⟨hub, ehfOn, aH, card, indep, conn, nbrs⟩ := hyp
  obtain ⟨hx, hy, hz⟩ := ordering_mem ord
  have mx := enc_mem_nbhdIn.mpr hx
  have my := enc_mem_nbhdIn.mpr hy
  have mz := enc_mem_nbhdIn.mpr hz
  exact ⟨indep x mx y my, indep x mx z mz, indep y my z mz⟩

/-- The configuration `Starts` of OrderedGoal (9217) for the ordering `x, y, z`. -/
theorem starts_of_ordering {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) :
    Starts G H (outsideIn G H a) a ![x, y, z] := by
  obtain ⟨nxy, nxz, nyz⟩ := ordering_stable hyp ord
  obtain ⟨⟨xH, ax⟩, ⟨yH, ay⟩, ⟨zH, az⟩⟩ := ordering_mem ord
  obtain ⟨hub, ehfOn, aH, card, indep, conn, nbrs⟩ := hyp
  obtain ⟨eq, xy, xz, yz⟩ := ord
  have nx := nbrs x (enc_mem_nbhdIn.mpr ⟨xH, ax⟩)
  have ny := nbrs y (enc_mem_nbhdIn.mpr ⟨yH, ay⟩)
  have nz := nbrs z (enc_mem_nbhdIn.mpr ⟨zH, az⟩)
  have v0 : (![x, y, z] : Fin 3 → V) 0 = x := rfl
  have v1 : (![x, y, z] : Fin 3 → V) 1 = y := rfl
  have v2 : (![x, y, z] : Fin 3 → V) 2 = z := rfl
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨aH, ?_, ?_, ?_⟩
  · rw [← outsideIn_eq_remaining]
    exact ⟨Finset.Subset.refl _, conn, fun u _ v hv _ => hv⟩
  · intro i
    rcases cases3 i with e | e | e
    · rw [e, v0]
      exact ⟨xH, ax, nx⟩
    · rw [e, v1]
      exact ⟨yH, ay, ny⟩
    · rw [e, v2]
      exact ⟨zH, az, nz⟩
  · intro i j ij
    rcases cases3 i with e | e | e <;> rcases cases3 j with e' | e' | e'
    · exact absurd (e.trans e'.symm) ij
    · rw [e, e', v0, v1]
      exact ⟨xy, nxy⟩
    · rw [e, e', v0, v2]
      exact ⟨xz, nxz⟩
    · rw [e, e', v1, v0]
      exact ⟨xy.symm, fun h => nxy h.symm⟩
    · exact absurd (e.trans e'.symm) ij
    · rw [e, e', v1, v2]
      exact ⟨yz, nyz⟩
    · rw [e, e', v2, v0]
      exact ⟨xz.symm, fun h => nxz h.symm⟩
    · rw [e, e', v2, v1]
      exact ⟨yz.symm, fun h => nyz h.symm⟩
    · exact absurd (e.trans e'.symm) ij

/-- `W = H - {a, z}` is `D ∪ {x, y}`. -/
theorem routeW_eq {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) :
    routeW H a z = insert x (insert y (outsideIn G H a)) := by
  obtain ⟨⟨xH, ax⟩, ⟨yH, ay⟩, ⟨zH, az⟩⟩ := ordering_mem ord
  have xz := ord.2.2.1
  have yz := ord.2.2.2
  ext u
  simp only [routeW, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨uz, ua, hu⟩
    rcases ordering_cases ord hu with h | h | h | h | h
    · exact absurd h ua
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h uz
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · rw [h]
      exact ⟨xz, ax.ne.symm, xH⟩
    · rw [h]
      exact ⟨yz, ay.ne.symm, yH⟩
    · obtain ⟨uH, ua, nadj⟩ := enc_mem_outsideIn.mp h
      exact ⟨fun e => nadj (by rw [e]; exact az), ua, uH⟩

/-- An `xy`-path in `W` as a `Between` of OrderedGoal; same length and vertices. -/
def toBetween {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Route G (routeW H a z) x y) :
    Between G (outsideIn G H a) x y :=
  castRoute (routeW_eq hyp ord) P

/-- A `Between` of OrderedGoal as an `xy`-path in `W`; same length and vertices. -/
def ofBetween {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Between G (outsideIn G H a) x y) :
    Route G (routeW H a z) x y :=
  castRoute (routeW_eq hyp ord).symm P

@[simp] theorem toBetween_n {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Route G (routeW H a z) x y) :
    (toBetween hyp ord P).n = P.n := rfl

@[simp] theorem toBetween_p {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Route G (routeW H a z) x y) :
    (toBetween hyp ord P).p = P.p := rfl

@[simp] theorem ofBetween_n {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Between G (outsideIn G H a) x y) :
    (ofBetween hyp ord P).n = P.n := rfl

@[simp] theorem ofBetween_p {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Between G (outsideIn G H a) x y) :
    (ofBetween hyp ord P).p = P.p := rfl

/-- `Rooted` of OrderedGoal (8614) for `W = H - {a, z}`. -/
theorem rooted_of_ordering {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) : Rooted G H (routeW H a z) x y a := by
  obtain ⟨nxy, nxz, nyz⟩ := ordering_stable hyp ord
  obtain ⟨⟨xH, ax⟩, ⟨yH, ay⟩, ⟨zH, az⟩⟩ := ordering_mem ord
  have aH : a ∈ H := hyp.2.2.1
  have mem : ∀ u, u ∈ routeW H a z → u ≠ z ∧ u ≠ a ∧ u ∈ H := by
    intro u hu
    simpa only [routeW, Finset.mem_erase] using hu
  refine ⟨fun u hu => (mem u hu).2.2, aH, fun h => (mem a h).2.1 rfl, ord.2.1, nxy, ax, ay, ?_⟩
  intro u hu edge
  obtain ⟨uz, ua, uH⟩ := mem u hu
  rcases ordering_cases ord uH with h | h | h | h | h
  · exact absurd h ua
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h uz
  · exact absurd edge (enc_mem_outsideIn.mp h).2.2

/-- "No neighbor of `z` on the path" in the two forms. -/
theorem missed_iff {W : Finset V} {x y : V} (z : V) (P : Route G W x y) :
    Missed z P ↔ ¬ SeesPath G z P.p P.n := by
  constructor
  · rintro h ⟨i, hi, adj⟩
    exact h i hi adj
  · intro h i hi adj
    exact h ⟨i, hi, adj⟩

/-- A path of `W - V(P)` is a path of `D` that avoids `P`. -/
theorem onPath_off_iff {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Route G (routeW H a z) x y)
    {e : ℕ → V} {d : ℕ} :
    OnPath G (routeW H a z \ pathVertices P.p P.n) e (d + 1) ↔
      OnPath G (outsideIn G H a) e (d + 1) ∧ ∀ j ≤ d, ∀ i ≤ P.n, e j ≠ P.p i := by
  have eqW := routeW_eq hyp ord
  have key : ∀ u, u ∈ routeW H a z \ pathVertices P.p P.n ↔
      u ∈ outsideIn G H a ∧ ∀ i ≤ P.n, u ≠ P.p i := by
    intro u
    constructor
    · intro h
      obtain ⟨hu, off⟩ := Finset.mem_sdiff.mp h
      have hu' : u ∈ insert x (insert y (outsideIn G H a)) := by
        rw [← eqW]
        exact hu
      have ne : ∀ i ≤ P.n, u ≠ P.p i := fun i hi e =>
        off (mem_pathPortion.mpr ⟨i, Nat.zero_le _, by omega, e⟩)
      refine ⟨?_, ne⟩
      rcases Finset.mem_insert.mp hu' with h | h
      · exact absurd (h.trans P.first.symm) (ne 0 (Nat.zero_le _))
      rcases Finset.mem_insert.mp h with h | h
      · exact absurd (h.trans P.last.symm) (ne P.n le_rfl)
      · exact h
    · rintro ⟨hu, ne⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [eqW]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
      · intro h
        obtain ⟨i, _, hi, e⟩ := mem_pathPortion.mp h
        exact ne i (by omega) e
  constructor
  · rintro ⟨mem, pair⟩
    exact ⟨⟨fun i hi => ((key _).mp (mem i hi)).1, pair⟩,
      fun j hj => ((key _).mp (mem j (by omega))).2⟩
  · rintro ⟨⟨mem, pair⟩, off⟩
    exact ⟨fun i hi => (key _).mpr ⟨mem i hi, off i (by omega)⟩, pair⟩

/-- The paper's `z`-arm at the edge `k` is `GapArm` of OrderedGoal (7172). -/
theorem isArmAt_iff_gapArm {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Route G (routeW H a z) x y)
    {k : ℕ} {f : ℕ → V} {m : ℕ} :
    IsArmAt G (routeW H a z) z P.p P.n k f m ↔
      GapArm G (outsideIn G H a) z P.p P.n k f m := by
  unfold IsArmAt
  constructor
  · rintro ⟨gap, path, first, contacts⟩
    obtain ⟨pd, apart⟩ := (onPath_off_iff hyp ord P).mp path
    exact ⟨pd, first, gap, apart, contacts⟩
  · intro arm
    exact ⟨arm.gap, (onPath_off_iff hyp ord P).mpr ⟨arm.path, arm.apart⟩, arm.first,
      arm.contacts⟩

/-- Two arms at distinct edges, in the two forms. -/
theorem twoArms_iff_twoGaps {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) (P : Route G (routeW H a z) x y) :
    TwoArms G (routeW H a z) z P.p P.n ↔ TwoGaps (outsideIn G H a) z (toBetween hyp ord P) := by
  constructor
  · rintro ⟨k, k', f, m, f', m', ne, a1, a2⟩
    exact ⟨k, k', ne, ⟨f, m, (isArmAt_iff_gapArm hyp ord P).mp a1⟩,
      ⟨f', m', (isArmAt_iff_gapArm hyp ord P).mp a2⟩⟩
  · rintro ⟨k, k', ne, ⟨f, m, a1⟩, ⟨f', m', a2⟩⟩
    exact ⟨k, k', f, m, f', m', ne, (isArmAt_iff_gapArm hyp ord P).mpr a1,
      (isArmAt_iff_gapArm hyp ord P).mpr a2⟩

/-- The ordering `x, y, z` has a path with no neighbor of `z` and two arms, in the two forms. -/
theorem doubleOrdering_iff {H : Finset V} {a x y z : V} (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a x y z) :
    DoubleOrdering G H a x y z ↔
      ∃ P : Between G (outsideIn G H a) x y, Missed z P ∧ TwoGaps (outsideIn G H a) z P := by
  constructor
  · rintro ⟨P, miss, two⟩
    exact ⟨toBetween hyp ord P, (missed_iff z (toBetween hyp ord P)).mpr miss,
      (twoArms_iff_twoGaps hyp ord P).mp two⟩
  · rintro ⟨P, miss, two⟩
    exact ⟨ofBetween hyp ord P, (missed_iff z P).mp miss,
      (twoArms_iff_twoGaps hyp ord (ofBetween hyp ord P)).mpr two⟩

theorem noSplit_of_naming {H : Finset V} {a : V} (hyp : NamingHyp G H a) : NoSplitTriple G H :=
  noSplitTriple_of_hubFree hyp.1

theorem noLoading_of_naming {H : Finset V} {a : V} (hyp : NamingHyp G H a) : NoLoading G H :=
  noLoading_of_hubFree hyp.1

end Enc

end EHFPaper
