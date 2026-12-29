import Statements.PaperSec6
import Statements.PaperBridge
import Statements.PaperS6bGlobal
import Statements.PaperS6bEnc

/-!
# Section 6.1.2-6.1.4: elementary changes (statements with an OrderedGoal counterpart)

Relates the paper's elementary change (`ElementaryAt`, `IsElementary`) to `Elementary` of
OrderedGoal (9145) and derives `Statement.elementaryReverse` and the forms with a whole-graph
even-hole-free hypothesis (`Global.*`) of lem:route-changes, -lost, -uniform, -first, -loss,
-end, -double from the OrderedGoal theorems.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-! ## The two encodings of an elementary change -/

section Runs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W : Finset V} {x y : V}

theorem p4_onPath_inj {S : Finset V} {f : ℕ → V} {n i j : ℕ} (path : OnPath G S f n)
    (hi : i < n) (hj : j < n) (eq : f i = f j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · exact False.elim ((path.2 i j lt hj).1 eq)
  · exact same
  · exact False.elim ((path.2 j i gt hi).1 eq.symm)

/-- The paper's change on an equal vertex set. -/
theorem p4_cast_at {W' : Finset V} (hW : W = W') {P Q : Route G W x y} {s h m e₁ e₂ : ℕ}
    (e : ElementaryAt G P Q s h m e₁ e₂) :
    ElementaryAt G (castRoute hW P) (castRoute hW Q) s h m e₁ e₂ := by
  subst hW
  exact e

/-- The private intervals of the two paths of a change of the paper. -/
theorem p4_runs {P Q : Route G W x y} {s h m e₁ e₂ : ℕ}
    (e : ElementaryAt G P Q s h m e₁ e₂) :
    PrivateRun P Q (s+1) (s+h-1) ∧ PrivateRun Q P (s+1) (s+m) := by
  obtain ⟨h2, m1, sh, size, front, back, fresh, _⟩ := e
  have onQ (i : ℕ) (hi : i ≤ P.n) (out : ¬ (s+1 ≤ i ∧ i ≤ s+h-1)) : P.p i ∈ vertices Q := by
    by_cases lo : i ≤ s
    · exact mem_vertices.mpr ⟨i, by omega, front i lo⟩
    · have eq := back (i - (s+h)) (by omega)
      rw [show s + h + (i - (s+h)) = i by omega] at eq
      exact mem_vertices.mpr ⟨s + m + 1 + (i - (s+h)), by omega, eq⟩
  have onP (j : ℕ) (hj : j ≤ Q.n) (out : ¬ (s+1 ≤ j ∧ j ≤ s+m)) : Q.p j ∈ vertices P := by
    by_cases lo : j ≤ s
    · exact mem_vertices.mpr ⟨j, by omega, (front j lo).symm⟩
    · have eq := back (j - (s+m+1)) (by omega)
      rw [show s + m + 1 + (j - (s+m+1)) = j by omega] at eq
      exact mem_vertices.mpr ⟨s + h + (j - (s+m+1)), by omega, eq.symm⟩
  refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩⟩
  · intro i hi
    constructor
    · intro out
      by_contra no
      exact out (onQ i hi no)
    · rintro ⟨lo, up⟩ mem
      obtain ⟨j, hj, eq⟩ := mem_vertices.mp mem
      by_cases c1 : j ≤ s
      · rw [front j c1] at eq
        have same := route_inj P (show j ≤ P.n by omega) hi eq
        omega
      by_cases c2 : j ≤ s + m
      · exact fresh (j - s) (by omega) (by omega) i hi
          (by rw [show s + (j - s) = j by omega]; exact eq)
      · have b := back (j - (s+m+1)) (by omega)
        rw [show s + m + 1 + (j - (s+m+1)) = j by omega] at b
        rw [b] at eq
        have same := route_inj P (show s + h + (j - (s+m+1)) ≤ P.n by omega) hi eq
        omega
  · intro j hj
    constructor
    · intro out
      by_contra no
      exact out (onP j hj no)
    · rintro ⟨lo, up⟩ mem
      obtain ⟨i, hi, eq⟩ := mem_vertices.mp mem
      exact fresh (j - s) (by omega) (by omega) i hi
        (by rw [show s + (j - s) = j by omega]; exact eq.symm)

/-- A change in the fixed orientation is a `FirstJunction` of OrderedGoal (9650). -/
theorem p4_first {P Q : Route G W x y} {s h m : ℕ} (e : ElementaryAt G P Q s h m 1 1) :
    FirstJunction P Q (s+1) (s+h-1) (s+m) := by
  obtain ⟨p, q⟩ := p4_runs e
  obtain ⟨h2, m1, sh, size, _, _, _, edge⟩ := e
  refine ⟨p, q, ?_⟩
  intro i j li ir lj jt
  have adj := edge (i - s) (j - s) (by omega) (by omega) (by omega) (by omega)
  rw [show s + (i - s) = i by omega, show s + (j - s) = j by omega] at adj
  exact adj.trans (by omega)

/-- A change in the other orientation: the junction joins the last private vertices. -/
theorem p4_last {P Q : Route G W x y} {s h m : ℕ} (e : ElementaryAt G P Q s h m (h - 1) m) :
    PrivateRun P Q (s+1) (s+h-1) ∧ PrivateRun Q P (s+1) (s+m) ∧
      Junction P Q (s+1) (s+h-1) (s+1) (s+m) (s+h-1) (s+m) := by
  obtain ⟨p, q⟩ := p4_runs e
  obtain ⟨h2, m1, sh, size, _, _, _, edge⟩ := e
  refine ⟨p, q, ?_⟩
  intro i j li ir lj jt
  have adj := edge (i - s) (j - s) (by omega) (by omega) (by omega) (by omega)
  rw [show s + (i - s) = i by omega, show s + (j - s) = j by omega] at adj
  exact adj.trans (by omega)

/-- An elementary change of the paper is an `Elementary` pair of OrderedGoal (9145). -/
theorem p4_elementary {P Q : Route G W x y} (e : IsElementary G P Q) : Elementary P Q := by
  obtain ⟨s, h, m, front | back⟩ := e
  · have move := p4_first front
    obtain ⟨_, size, pre, suf⟩ := common_ends move.old move.newRun
    exact ⟨s+1, s+h-1, s+m, move.old, move.newRun, size, pre, suf, Or.inl move.edge⟩
  · obtain ⟨p, q, edge⟩ := p4_last back
    obtain ⟨_, size, pre, suf⟩ := common_ends p q
    exact ⟨s+1, s+h-1, s+m, p, q, size, pre, suf, Or.inr edge⟩

/-- An `Elementary` pair of OrderedGoal is an elementary change of the paper. -/
theorem p4_isElementary {P Q : Route G W x y} (e : Elementary P Q) : IsElementary G P Q := by
  obtain ⟨l, r, t, p, q, size, pre, suf, junction⟩ := e
  have lp := p.pos
  have lr := p.order
  have rn := p.last
  have lt := q.order
  have tn := q.last
  have build (e₁ e₂ : ℕ)
      (edge : ∀ i j, l ≤ i → i ≤ r → l ≤ j → j ≤ t →
        (G.Adj (P.p i) (Q.p j) ↔ i = l - 1 + e₁ ∧ j = l - 1 + e₂)) :
      ElementaryAt G P Q (l-1) (r-l+2) (t-l+1) e₁ e₂ := by
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (pre i (by omega)).symm
    · intro i hi
      have b := suf (P.n - (r+1+i)) (by omega)
      rw [show P.n - (P.n - (r+1+i)) = r+1+i by omega,
        show Q.n - (P.n - (r+1+i)) = t+1+i by omega] at b
      rw [show l - 1 + (t - l + 1) + 1 + i = t+1+i by omega,
        show l - 1 + (r - l + 2) + i = r+1+i by omega]
      exact b.symm
    · intro j j1 jm i hi eq
      have out := (q.exactRange (l - 1 + j) (by omega)).mpr ⟨by omega, by omega⟩
      exact out (mem_vertices.mpr ⟨i, hi, eq.symm⟩)
    · intro i j i1 ih j1 jm
      exact (edge (l-1+i) (l-1+j) (by omega) (by omega) (by omega) (by omega)).trans
        (by omega)
  rcases junction with first | last
  · exact ⟨l-1, r-l+2, t-l+1, Or.inl (build 1 1
      (fun i j a b c d => (first i j a b c d).trans (by omega)))⟩
  · exact ⟨l-1, r-l+2, t-l+1, Or.inr (build (r-l+2-1) (t-l+1)
      (fun i j a b c d => (last i j a b c d).trans (by omega)))⟩

end Runs

/-- paper.tex 2149: the reverse of an elementary change is an elementary change. -/
theorem elementaryReverse_holds : Statement.elementaryReverse := by
  intro V _ _ G _ W x y P P' e
  exact p4_isElementary (elementary_symm (p4_elementary e))

/-- lem:route-changes (paper.tex 2222-2224) for a graph that is even-hole-free as a whole. -/
theorem routeChanges_global : Global.routeChanges := by
  intro V _ _ G _ H a x y z ehf hyp ord P
  have base : ElementaryReach G P P := Relation.ReflTransGen.refl
  refine path_color ehf (rooted_of_ordering hyp ord) (noSplit_of_naming hyp)
    (fun Q => ElementaryReach G P Q) ?_ ?_ ⟨P, base⟩
  · intro A B same reach
    have reach' : Relation.ReflTransGen
        (fun A B : Route G (routeW H a z) x y => IsElementary G A B ∨ SamePath G A B) P A := reach
    exact Relation.ReflTransGen.tail reach' (Or.inr same)
  · intro A B e reach
    have reach' : Relation.ReflTransGen
        (fun A B : Route G (routeW H a z) x y => IsElementary G A B ∨ SamePath G A B) P A := reach
    exact Relation.ReflTransGen.tail reach' (Or.inl (p4_isElementary e))

/-! ## Copies of private lemmas of OrderedGoal -/

section CopyLoss

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D : Finset V} {s : Fin 3 → V} {a : V} {i j h : Fin 3}
  {P Q : Between G D (s i) (s j)} {k m : ℕ} {f : ℕ → V}

/-- Copy of `between_long` (OrderedGoal 10628, private). -/
theorem p4_between_long (cfg : Starts G J D a s) (named : Naming i j h)
    (R : Between G D (s i) (s j)) : 2 ≤ R.n := by
  by_contra few
  obtain ⟨diff, miss⟩ := cfg.stable i j named.1
  rcases (show R.n = 0 ∨ R.n = 1 by omega) with zero | one
  · have eq := R.last
    rw [zero, R.first] at eq
    exact diff eq
  · have edge := (R.path.2 0 R.n (by omega) (by omega)).2.mpr one.symm
    rw [R.first, R.last] at edge
    exact miss edge

/-- Copy of `prepend_third` (OrderedGoal 10640, private). -/
theorem p4_prepend (cfg : Starts G J D a s) (named : Naming i j h)
    (freeP : Missed (s h) P) (freeQ : Missed (s h) Q)
    (arm : GapArm G D (s h) P.p P.n k f m)
    (absent : ∀ u ≤ m, ∀ v ≤ Q.n, f u ≠ Q.p v ∧ ¬ G.Adj (f u) (Q.p v)) :
    ∃ g, LostGap (s h) P Q k g (m+1) := by
  let g : ℕ → V
    | 0 => s h
    | u+1 => f u
  refine ⟨g, ?_, rfl, arm.gap, ?_, ?_, ?_⟩
  · constructor
    · intro u hu
      cases u with
      | zero => exact Finset.mem_insert_self _ _
      | succ u => exact Finset.mem_insert_of_mem (arm.path.1 u (by omega))
    · intro u v uv vn
      cases v with
      | zero => omega
      | succ v =>
        cases u with
        | zero =>
          change s h ≠ f v ∧ (G.Adj (s h) (f v) ↔ 0+1 = v+1)
          exact ⟨fun eq => start_outside cfg h (eq.symm ▸ arm.path.1 v (by omega)),
            (arm.first v (by omega)).trans (by omega)⟩
        | succ u =>
          obtain ⟨diff, adj⟩ := arm.path.2 u v (by omega) (by omega)
          exact ⟨diff, adj.trans (by omega)⟩
  · intro u hu v hv
    cases u with
    | zero => exact third_outside cfg named P v hv
    | succ u => exact arm.apart u (by omega) v hv
  · intro u hu v hv
    cases u with
    | zero => exact iff_of_false (freeP v hv) (by omega)
    | succ u => exact (arm.contacts u (by omega) v hv).trans (by omega)
  · intro u hu v hv
    cases u with
    | zero => exact ⟨third_outside cfg named Q v hv, freeQ v hv⟩
    | succ u => exact absent u (by omega) v hv

end CopyLoss

section CopyEnd

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D E U : Finset V} {s : Fin 3 → V} {i j h : Fin 3} {a e : V}
  {P : Between G D (s i) (s j)} {k m : ℕ} {f : ℕ → V}

/-- Copy of `end_away_impossible` (OrderedGoal 13321, private). -/
theorem p4_end_away (ehf : EvenHoleFree G) (wheel : NoSplitTriple G J)
    (cfg : Starts G J D a s) (named : Naming i j h) (free : Missed (s h) P)
    (endSet : EndPiece (s h) P (insert e U) e)
    (arm : GapArm G D (s h) P.p P.n k f m)
    (far : Far G (pathPortion f 0 (m+1)) U) : False := by
  have mem (b : ℕ) (bm : b ≤ m) : f b ∈ pathPortion f 0 (m+1) :=
    mem_pathPortion.mpr ⟨b, Nat.zero_le _, by omega, rfl⟩
  have outside (b : ℕ) (bm : b ≤ m) : f b ∉ insert e U := by
    intro hit
    rcases Finset.mem_insert.mp hit with eq | inside
    · have ye := (endSet.contacts e endSet.last P.n le_rfl).2.mpr ⟨rfl, rfl⟩
      rw [← eq] at ye
      have tip := ((arm.contacts b bm P.n le_rfl).mp ye).1
      have edge := (arm.contacts b bm k arm.gap.le).mpr ⟨tip, Or.inl rfl⟩
      have last := ((endSet.contacts _ hit k arm.gap.le).2.mp edge).2
      exact (Nat.ne_of_lt arm.gap) last
    · exact (far _ (mem b bm) _ inside).1 rfl
  have only (b : ℕ) (bm : b ≤ m) (u : V) (hu : u ∈ insert e U)
      (adj : G.Adj (f b) u) : u = e :=
    (Finset.mem_insert.mp hu).resolve_right (fun h => (far _ (mem b bm) _ h).2 adj)
  by_cases later : ∃ b, 0 < b ∧ b ≤ m ∧ G.Adj e (f b)
  · exact end_at_later ehf wheel cfg named endSet free arm outside only later
  by_cases first : G.Adj e (f 0)
  · refine end_at_first ehf cfg named endSet free arm outside first ?_
    intro b bm adj
    by_contra nonzero
    exact later ⟨b, by omega, bm, adj⟩
  have sees : ∃ c ∈ pathPortion f 0 (m+1), G.Adj (s h) c :=
    ⟨_, mem 0 (Nat.zero_le _), (arm.first 0 (Nat.zero_le _)).mpr rfl⟩
  refine end_piece_theta ehf cfg named endSet (arm_attached (P := P) arm) sees ?_
  intro c hc u hu
  obtain ⟨b, _, bm, rfl⟩ := mem_pathPortion.mp hc
  have le : b ≤ m := by omega
  refine ⟨fun eq => outside b le (eq.symm ▸ hu), ?_⟩
  intro adj
  rw [only b le u hu adj] at adj
  by_cases zero : b = 0
  · rw [zero] at adj
    exact first adj.symm
  exact later ⟨b, by omega, le, adj.symm⟩

end CopyEnd

section CopyReflect

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Finset V} {x y z : V} {P Q : Between G D x y} {l r t k m : ℕ} {f : ℕ → V}

/-- Copy of `reflected_run` (OrderedGoal 12395, private). -/
theorem p4_reflected_run (p : PrivateRun P Q l r) :
    PrivateRun (reverseBetween P) (reverseBetween Q) (P.n-r) (P.n-l) := by
  have same : vertices (reverseBetween Q) = vertices Q := by
    ext u
    rw [mem_vertices, mem_vertices]
    change (∃ i ≤ Q.n, Q.p (Q.n-i) = u) ↔ _
    constructor
    · rintro ⟨i, _, eq⟩
      exact ⟨Q.n-i, Nat.sub_le _ _, eq⟩
    · rintro ⟨i, hi, eq⟩
      refine ⟨Q.n-i, Nat.sub_le _ _, ?_⟩
      rw [Nat.sub_sub_self hi, eq]
  have pos := p.pos
  have lo := p.order
  have hi := p.last
  refine ⟨by omega, by omega, ?_, ?_⟩
  · change P.n-l < P.n
    omega
  · intro i bound
    change i ≤ P.n at bound
    rw [same]
    change P.p (P.n-i) ∉ vertices Q ↔ _
    rw [p.exactRange (P.n-i) (Nat.sub_le _ _)]
    omega

/-- Copy of `reflected_junction` (OrderedGoal 12420, private). -/
theorem p4_reflected_junction (p : PrivateRun P Q l r) (q : PrivateRun Q P l t)
    (same : P.n-r = Q.n-t) (edge : Junction P Q l r l t r t) :
    FirstJunction (reverseBetween P) (reverseBetween Q) (P.n-r) (P.n-l) (Q.n-l) := by
  refine ⟨p4_reflected_run p, ?_, ?_⟩
  · rw [same]
    exact p4_reflected_run q
  · intro i j li ir lj jt
    have lr := p.order
    have lt := q.order
    have rn := p.last
    have tn := q.last
    change G.Adj (P.p (P.n-i)) (Q.p (Q.n-j)) ↔ i = P.n-r ∧ j = P.n-r
    rw [edge (P.n-i) (Q.n-j) (by omega) (by omega) (by omega) (by omega)]
    omega

end CopyReflect

/-! ## The lemmas for an ordering given as a function `s : Fin 3 → V` -/

section Cores

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : Finset V} {a : V} {s : Fin 3 → V}

theorem p4_named : Naming (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩

/-- The ordering `x, y, z` as a function on `Fin 3`, with the configuration of OrderedGoal. -/
theorem p4_frame {x y z : V} (hyp : NamingHyp G H a) (ord : IsNeighborOrdering G H a x y z) :
    ∃ s : Fin 3 → V, s 0 = x ∧ s 1 = y ∧ s 2 = z ∧ Starts G H (outsideIn G H a) a s :=
  ⟨![x, y, z], rfl, rfl, rfl, starts_of_ordering hyp ord⟩

theorem p4_sub_ne {n k k' : ℕ} (hk : k < n) (hk' : k' < n) (diff : k ≠ k') :
    n - (k + 1) ≠ n - (k' + 1) := by
  omega

/-- Every naming of the three positions gives an ordering. -/
theorem p4_perm (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2)) {i j k : Fin 3}
    (named : Naming i j k) : IsNeighborOrdering G H a (s i) (s j) (s k) := by
  obtain ⟨ij, ik, jk⟩ := named
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl ij
    | exact absurd rfl ik
    | exact absurd rfl jk
    | exact ord
    | exact ordering_swap_yz ord
    | exact ordering_swap_xy ord
    | exact ordering_swap_yz (ordering_swap_xy ord)
    | exact ordering_swap_xy (ordering_swap_yz ord)
    | exact ordering_swap_xy (ordering_swap_yz (ordering_swap_xy ord))

/-- lem:route-uniform for the ordering `s`. -/
theorem p4_uniform (ehf : EvenHoleFree G) (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2))
    (cfg : Starts G H (outsideIn G H a) a s)
    (none : ∀ x y z, IsNeighborOrdering G H a x y z → ¬ DoubleOrdering G H a x y z)
    (seed : ∃ P : Route G (routeW H a (s 2)) (s 0) (s 1), ¬ SeesPath G (s 2) P.p P.n) :
    ∀ P : Route G (routeW H a (s 2)) (s 0) (s 1), ¬ SeesPath G (s 2) P.p P.n := by
  have none' : ¬ DoubleChoice G (outsideIn G H a) s := by
    rintro ⟨i, j, k, named, R, miss, two⟩
    have ord' := p4_perm ord named
    exact none _ _ _ ord' ((doubleOrdering_iff hyp ord').mpr ⟨R, miss, two⟩)
  obtain ⟨P₀, free₀⟩ := seed
  have seed' : ∃ R : Between G (outsideIn G H a) (s 0) (s 1), Missed (s 2) R :=
    ⟨toBetween hyp ord P₀, fun i hi adj => free₀ ⟨i, hi, adj⟩⟩
  have all := missed_of_no_double ehf (noSplit_of_naming hyp) cfg none' p4_named seed'
  rintro P ⟨i, hi, adj⟩
  exact all (toBetween hyp ord P) i hi adj

/-- lem:route-first for the ordering `s`. -/
theorem p4_first_contacts (ehf : EvenHoleFree G) (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2))
    (cfg : Starts G H (outsideIn G H a) a s)
    (Q : Route G (routeW H a (s 2)) (s 0) (s 1)) (free : ¬ SeesPath G (s 2) Q.p Q.n)
    (f : ℕ → V) (m : ℕ)
    (path : OnPath G (routeW H a (s 2) \ pathVertices Q.p Q.n) f (m + 1))
    (first : ∀ j ≤ m, G.Adj (s 2) (f j) ↔ j = 0)
    (tip : ∀ j ≤ m, SeesPath G (f j) Q.p Q.n ↔ j = m) :
    IsArmOn G (routeW H a (s 2)) (s 2) Q.p Q.n f m ∨
      (∀ i ≤ Q.n, G.Adj (f m) (Q.p i) ↔ i = 0) ∨
      (∀ i ≤ Q.n, G.Adj (f m) (Q.p i) ↔ i = Q.n) := by
  obtain ⟨pathD, apart⟩ := (onPath_off_iff hyp ord Q).mp path
  have freeR : Missed (s 2) (toBetween hyp ord Q) := fun i hi adj => free ⟨i, hi, adj⟩
  have inj (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (eq : f i = f j) : i = j :=
    p4_onPath_inj pathD (by omega) (by omega) eq
  have tipMem : f m ∈ pathPortion f 0 (m+1) :=
    mem_pathPortion.mpr ⟨m, Nat.zero_le _, by omega, rfl⟩
  have set : FirstSet (s 2) (toBetween hyp ord Q) (pathPortion f 0 (m+1)) (f m) := by
    refine ⟨?_, portion_joined G pathD (by omega) le_rfl,
      ⟨f 0, mem_pathPortion.mpr ⟨0, le_rfl, by omega, rfl⟩, (first 0 (Nat.zero_le _)).mpr rfl⟩,
      tipMem, ?_, ?_⟩
    · intro t ht
      obtain ⟨j, _, jm, rfl⟩ := mem_pathPortion.mp ht
      exact pathD.1 j jm
    · intro t ht k hk
      obtain ⟨j, _, jm, rfl⟩ := mem_pathPortion.mp ht
      exact apart j (by omega) k hk
    · intro t ht k hk adj
      obtain ⟨j, _, jm, rfl⟩ := mem_pathPortion.mp ht
      have same := (tip j (by omega)).mp ⟨k, hk, adj⟩
      rw [same]
  have hit : ∃ k ≤ (toBetween hyp ord Q).n, G.Adj (f m) ((toBetween hyp ord Q).p k) :=
    (tip m le_rfl).mpr rfl
  rcases first_set_contacts ehf cfg p4_named freeR set hit with last | start | ⟨k, att⟩
  · right
    right
    intro i hi
    have c : G.Adj (f m) (Q.p i) ↔ f m = f m ∧ i = Q.n := (last.contacts (f m) tipMem i hi).2
    exact c.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · right
    left
    intro i hi
    have c : G.Adj (f m) (Q.p (Q.n - (Q.n - i))) ↔ f m = f m ∧ Q.n - i = Q.n :=
      (start.contacts (f m) tipMem (Q.n - i) (Nat.sub_le _ _)).2
    rw [Nat.sub_sub_self hi] at c
    exact c.trans ⟨fun h => by have := h.2; omega, fun h => ⟨rfl, by omega⟩⟩
  · left
    have gap : k < Q.n := att.gap
    refine ⟨k, gap, path, first, ?_⟩
    intro j hj i hi
    have c : G.Adj (f j) (Q.p i) ↔ f j = f m ∧ (i = k ∨ i = k + 1) :=
      att.exactEdges (f j) (mem_pathPortion.mpr ⟨j, Nat.zero_le _, by omega, rfl⟩) i hi
    exact c.trans ⟨fun h => ⟨inj j m hj le_rfl h.1, h.2⟩, fun h => ⟨by rw [h.1], h.2⟩⟩

/-- lem:route-end for the ordering `s`. -/
theorem p4_end (ehf : EvenHoleFree G) (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2))
    (cfg : Starts G H (outsideIn G H a) a s)
    (P : Route G (routeW H a (s 2)) (s 0) (s 1)) (free : ¬ SeesPath G (s 2) P.p P.n)
    (f : ℕ → V) (m : ℕ) (arm : IsArmOn G (routeW H a (s 2)) (s 2) P.p P.n f m)
    (e : ℕ → V) (d : ℕ)
    (path : OnPath G (routeW H a (s 2) \ pathVertices P.p P.n) e (d + 1))
    (first : ∀ j ≤ d, G.Adj (s 2) (e j) ↔ j = 0)
    (edges : ∀ j ≤ d, ∀ i ≤ P.n, G.Adj (e j) (P.p i) ↔ j = d ∧ i = 0) :
    (∃ j ≤ d, ∃ l ≤ m, e j = f l) ∨ (∃ j < d, ∃ l ≤ m, G.Adj (e j) (f l)) := by
  by_contra no
  have distinct : ∀ j ≤ d, ∀ l ≤ m, e j ≠ f l :=
    fun j hj l hl eq => no (Or.inl ⟨j, hj, l, hl, eq⟩)
  have nonadj : ∀ j < d, ∀ l ≤ m, ¬ G.Adj (e j) (f l) :=
    fun j hj l hl adj => no (Or.inr ⟨j, hj, l, hl, adj⟩)
  obtain ⟨k, armAt⟩ := arm
  have gap : GapArm G (outsideIn G H a) (s 2) (toBetween hyp ord P).p (toBetween hyp ord P).n
      k f m := (isArmAt_iff_gapArm hyp ord P).mp armAt
  obtain ⟨pathD, apart⟩ := (onPath_off_iff hyp ord P).mp path
  have named : Naming (1 : Fin 3) 0 2 := ⟨by decide, by decide, by decide⟩
  have freeR : Missed (s 2) (reverseBetween (toBetween hyp ord P)) :=
    fun i _ adj => free ⟨P.n - i, Nat.sub_le _ _, adj⟩
  have gapR := reflected_arm (toBetween hyp ord P) gap
  have inj (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (eq : e i = e j) : i = j :=
    p4_onPath_inj pathD (by omega) (by omega) eq
  have setEq : pathPortion e 0 (d+1) = insert (e d) (pathPortion e 0 d) := by
    ext u
    rw [Finset.mem_insert, mem_pathPortion, mem_pathPortion]
    constructor
    · rintro ⟨j, _, jd, rfl⟩
      by_cases last : j = d
      · exact Or.inl (by rw [last])
      · exact Or.inr ⟨j, Nat.zero_le _, by omega, rfl⟩
    · rintro (rfl | ⟨j, _, jd, rfl⟩)
      · exact ⟨d, Nat.zero_le _, by omega, rfl⟩
      · exact ⟨j, Nat.zero_le _, by omega, rfl⟩
  have memE (u : V) (hu : u ∈ insert (e d) (pathPortion e 0 d)) : ∃ j ≤ d, u = e j := by
    rw [← setEq] at hu
    obtain ⟨j, _, jd, eq⟩ := mem_pathPortion.mp hu
    exact ⟨j, by omega, eq⟩
  have endSet : EndPiece (s 2) (reverseBetween (toBetween hyp ord P))
      (insert (e d) (pathPortion e 0 d)) (e d) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
    · intro u hu
      obtain ⟨j, jd, rfl⟩ := memE u hu
      exact pathD.1 j (by omega)
    · rw [← setEq]
      exact portion_joined G pathD (by omega) le_rfl
    · refine ⟨e d, Finset.mem_insert_self _ _, ?_⟩
      have adj := (edges d le_rfl 0 (Nat.zero_le _)).mpr ⟨rfl, rfl⟩
      rw [P.first] at adj
      exact adj.symm
    · refine ⟨e 0, ?_, (first 0 (Nat.zero_le _)).mpr rfl⟩
      rw [← setEq]
      exact mem_pathPortion.mpr ⟨0, le_rfl, by omega, rfl⟩
    · intro u hu i hi
      obtain ⟨j, jd, rfl⟩ := memE u hu
      have hi' : i ≤ P.n := hi
      have c := edges j jd (P.n - i) (Nat.sub_le _ _)
      have c' : G.Adj (e j) (P.p (P.n - i)) ↔ e j = e d ∧ i = P.n :=
        c.trans ⟨fun h => ⟨by rw [h.1], by have := h.2; omega⟩,
          fun h => ⟨inj j d jd le_rfl h.1, by have := h.2; omega⟩⟩
      exact ⟨apart j jd (P.n - i) (Nat.sub_le _ _), c'⟩
  refine p4_end_away ehf (noSplit_of_naming hyp) cfg named freeR endSet gapR ?_
  intro c hc u hu
  obtain ⟨l, _, lm, rfl⟩ := mem_pathPortion.mp hc
  obtain ⟨j, _, jd, rfl⟩ := mem_pathPortion.mp hu
  exact ⟨fun eq => distinct j (by omega) l (by omega) eq.symm,
    fun adj => nonadj j jd l (by omega) adj.symm⟩

/-- Consequences of a lost gap at a change in the fixed orientation: the gap lies inside the
replaced segment, the segment ends at the last vertex, and the ordering `x, z, y` has a path
with two arms. -/
theorem p4_lost_end (ehf : EvenHoleFree G) (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2))
    (cfg : Starts G H (outsideIn G H a) a s)
    {R R' : Between G (outsideIn G H a) (s 0) (s 1)} {l r t k m : ℕ} {g : ℕ → V}
    (move : FirstJunction R R' l r t) (lost : LostGap (s 2) R R' k g m) :
    (l ≤ k ∧ k < r) ∧ R.n = r + 1 ∧ DoubleOrdering G H a (s 0) (s 2) (s 1) := by
  have root := rooted_pair G cfg p4_named.1
  have az := (cfg.near 2).2.1
  obtain ⟨endP, endQ⟩ := loss_endpoint ehf root az move lost
  obtain ⟨T, turn⟩ := turn_third move lost endP
  refine ⟨lost_inside move lost, endP, ?_⟩
  exact (doubleOrdering_iff hyp (ordering_swap_yz ord)).mpr
    ⟨T, turn.missed, turned_gaps move lost endP endQ turn⟩

/-- lem:route-loss for the ordering `s`. -/
theorem p4_loss (ehf : EvenHoleFree G) (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2))
    (cfg : Starts G H (outsideIn G H a) a s)
    (P P' : Route G (routeW H a (s 2)) (s 0) (s 1)) (b h m : ℕ)
    (freeP : ¬ SeesPath G (s 2) P.p P.n) (freeQ : ¬ SeesPath G (s 2) P'.p P'.n)
    (front : ElementaryFront G P P' b h m)
    (k : ℕ) (f : ℕ → V) (l : ℕ) (arm : IsArmAt G (routeW H a (s 2)) (s 2) P.p P.n k f l)
    (none : ∀ l' ≤ l, ¬ IsArmOn G (routeW H a (s 2)) (s 2) P'.p P'.n f l') :
    (∀ j ≤ l, ∀ i ≤ P'.n, f j ≠ P'.p i ∧ ¬ G.Adj (f j) (P'.p i)) ∧
      (∃ i, 1 ≤ i ∧ i + 1 < h ∧ k = b + i ∧ P.p (b + h) = s 1) ∧
      DoubleOrdering G H a (s 0) (s 2) (s 1) := by
  have named := p4_named
  have hub := noLoading_of_naming hyp
  have fP : Missed (s 2) (toBetween hyp ord P) := fun i hi adj => freeP ⟨i, hi, adj⟩
  have fQ : Missed (s 2) (toBetween hyp ord P') := fun i hi adj => freeQ ⟨i, hi, adj⟩
  have gap : GapArm G (outsideIn G H a) (s 2) (toBetween hyp ord P).p (toBetween hyp ord P).n
      k f l := (isArmAt_iff_gapArm hyp ord P).mp arm
  have pn := p4_between_long cfg named (toBetween hyp ord P)
  have qn := p4_between_long cfg named (toBetween hyp ord P')
  have absent : ∀ u ≤ l, ∀ v ≤ (toBetween hyp ord P').n,
      f u ≠ (toBetween hyp ord P').p v ∧ ¬ G.Adj (f u) ((toBetween hyp ord P').p v) := by
    rcases classify_arm (P := toBetween hyp ord P) (Q := toBetween hyp ord P') ehf cfg named
      gap fQ with transfer | first | last | lost
    · obtain ⟨t, tl, e, armQ⟩ := transfer
      exact False.elim (none t tl ⟨e, (isArmAt_iff_gapArm hyp ord P').mpr armQ⟩)
    · have hit := (first.touches l le_rfl 0 (Nat.zero_le _)).mpr ⟨rfl, rfl⟩
      rw [(toBetween hyp ord P').first] at hit
      have eq : k = 0 := by
        have contact := (gap.contacts l le_rfl 0 (Nat.zero_le _)).mp
          (by rw [(toBetween hyp ord P).first]; exact hit)
        have := contact.2
        omega
      subst eq
      obtain ⟨g, d, load⟩ := load_from_first pn qn gap fQ first
      exact False.elim (hub _ a s cfg 0 1 2 named (toBetween hyp ord P) pn fP f l gap g d load)
    · obtain ⟨A, B, an, bn, shifted, fa, fb, one⟩ := reverse_loading gap fP fQ last
      have la : 2 ≤ A.n := by omega
      have lb : 2 ≤ B.n := by omega
      obtain ⟨g, d, load⟩ := load_from_first la lb shifted fb one
      exact False.elim (hub _ a s cfg 1 0 2 ⟨by decide, by decide, by decide⟩
        A la fa f l shifted g d load)
    · exact lost
  have front' : ElementaryAt G P P' b h m 1 1 := front
  have h2 : 2 ≤ h := front'.1
  have move := p4_first (p4_cast_at (routeW_eq hyp ord) front')
  obtain ⟨g, lost⟩ := p4_prepend cfg named fP fQ gap absent
  obtain ⟨⟨lk, kr⟩, endP, double⟩ := p4_lost_end ehf hyp ord cfg move lost
  have endP' : P.n = b + h - 1 + 1 := endP
  refine ⟨absent, ⟨k - b, by omega, by omega, by omega, ?_⟩, double⟩
  rw [show b + h = P.n by omega]
  exact P.last

/-- lem:route-lost for the ordering `s`. -/
theorem p4_lost (ehf : EvenHoleFree G) (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2))
    (cfg : Starts G H (outsideIn G H a) a s)
    (P P' : Route G (routeW H a (s 2)) (s 0) (s 1)) (b h m : ℕ)
    (front : ElementaryFront G P P' b h m)
    (g : ℕ → V) (d i : ℕ) (d1 : 1 ≤ d) (path : OnPath G H g (d + 1)) (g0 : g 0 = a)
    (g1 : g 1 = s 2)
    (off : ∀ j ≤ d, g j ∉ pathVertices P.p P.n ∪ pathVertices P'.p P'.n)
    (i1 : 1 ≤ i) (ih : i + 1 < h)
    (edges : ∀ j ≤ d, ∀ u ∈ pathVertices P.p P.n ∪ pathVertices P'.p P'.n,
      G.Adj (g j) u ↔
        (j = 0 ∧ (u = s 0 ∨ u = s 1)) ∨ (j = d ∧ (u = P.p (b + i) ∨ u = P.p (b + i + 1)))) :
    P.p (b + h) = s 1 ∧ DoubleOrdering G H a (s 0) (s 2) (s 1) := by
  have front' : ElementaryAt G P P' b h m 1 1 := front
  have h2 : 2 ≤ h := front'.1
  have bh : b + h ≤ P.n := front'.2.2.1
  have move := p4_first (p4_cast_at (routeW_eq hyp ord) front')
  have memP (v : ℕ) (hv : v ≤ P.n) :
      P.p v ∈ pathVertices P.p P.n ∪ pathVertices P'.p P'.n :=
    Finset.mem_union_left _ (mem_pathPortion.mpr ⟨v, Nat.zero_le _, by omega, rfl⟩)
  have memQ (v : ℕ) (hv : v ≤ P'.n) :
      P'.p v ∈ pathVertices P.p P.n ∪ pathVertices P'.p P'.n :=
    Finset.mem_union_right _ (mem_pathPortion.mpr ⟨v, Nat.zero_le _, by omega, rfl⟩)
  have offP (j : ℕ) (hj : j ≤ d) (v : ℕ) (hv : v ≤ P.n) : g j ≠ P.p v := by
    intro eq
    apply off j hj
    rw [eq]
    exact memP v hv
  have offQ (j : ℕ) (hj : j ≤ d) (v : ℕ) (hv : v ≤ P'.n) : g j ≠ P'.p v := by
    intro eq
    apply off j hj
    rw [eq]
    exact memQ v hv
  have ga (j : ℕ) (j1 : 1 ≤ j) (jd : j ≤ d) : g j ≠ a := by
    intro eq
    rw [← g0] at eq
    exact (path.2 0 j (by omega) (by omega)).1 eq.symm
  have lost : LostGap (s 2) (toBetween hyp ord P) (toBetween hyp ord P') (b + i)
      (fun j => g (j + 1)) (d - 1) := by
    refine ⟨⟨?_, ?_⟩, g1, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have mem := path.1 (j + 1) (by omega)
      show g (j + 1) ∈ insert (s 2) (outsideIn G H a)
      rcases ordering_cases ord mem with e | e | e | e | e
      · exact False.elim (ga (j + 1) (by omega) (by omega) e)
      · exact False.elim (offP (j + 1) (by omega) 0 (Nat.zero_le _) (e.trans P.first.symm))
      · exact False.elim (offP (j + 1) (by omega) P.n le_rfl (e.trans P.last.symm))
      · rw [e]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem e
    · intro u v uv vd
      obtain ⟨diff, adj⟩ := path.2 (u + 1) (v + 1) (by omega) (by omega)
      exact ⟨diff, adj.trans (by omega)⟩
    · show b + i < P.n
      omega
    · intro j hj v hv
      exact offP (j + 1) (by omega) v hv
    · intro j hj v hv
      have hv' : v ≤ P.n := hv
      have c := edges (j + 1) (by omega) (P.p v) (memP v hv')
      show G.Adj (g (j + 1)) (P.p v) ↔ j = d - 1 ∧ (v = b + i ∨ v = b + i + 1)
      constructor
      · intro adj
        rcases c.mp adj with ⟨z0, _⟩ | ⟨jd, eq⟩
        · omega
        · refine ⟨by omega, ?_⟩
          rcases eq with eq | eq
          · exact Or.inl (route_inj P hv' (show b + i ≤ P.n by omega) eq)
          · exact Or.inr (route_inj P hv' (show b + i + 1 ≤ P.n by omega) eq)
      · rintro ⟨jd, eq⟩
        refine c.mpr (Or.inr ⟨by omega, ?_⟩)
        rcases eq with eq | eq
        · exact Or.inl (by rw [eq])
        · exact Or.inr (by rw [eq])
    · intro j hj v hv
      have hv' : v ≤ P'.n := hv
      refine ⟨offQ (j + 1) (by omega) v hv', ?_⟩
      intro adj
      have priv (w : ℕ) (lo : b + 1 ≤ w) (hi : w ≤ b + h - 1) : P'.p v ≠ P.p w := by
        intro e
        have wn : w ≤ (toBetween hyp ord P).n := show w ≤ P.n by omega
        exact (move.old.exactRange w wn).mpr ⟨lo, hi⟩ (mem_vertices.mpr ⟨v, hv, e⟩)
      rcases (edges (j + 1) (by omega) (P'.p v) (memQ v hv')).mp adj with ⟨z0, _⟩ | ⟨_, eq⟩
      · omega
      · rcases eq with eq | eq
        · exact priv (b + i) (by omega) (by omega) eq
        · exact priv (b + i + 1) (by omega) (by omega) eq
  obtain ⟨_, endP, double⟩ := p4_lost_end ehf hyp ord cfg move lost
  have endP' : P.n = b + h - 1 + 1 := endP
  refine ⟨?_, double⟩
  rw [show b + h = P.n by omega]
  exact P.last

/-- lem:route-double for the ordering `s`. -/
theorem p4_double (ehf : EvenHoleFree G) (hyp : NamingHyp G H a)
    (ord : IsNeighborOrdering G H a (s 0) (s 1) (s 2))
    (cfg : Starts G H (outsideIn G H a) a s)
    (P P' : Route G (routeW H a (s 2)) (s 0) (s 1))
    (freeP : ¬ SeesPath G (s 2) P.p P.n) (freeQ : ¬ SeesPath G (s 2) P'.p P'.n)
    (e : IsElementary G P P')
    (k k' : ℕ) (f : ℕ → V) (m : ℕ) (f' : ℕ → V) (m' : ℕ) (diff : k ≠ k')
    (arm : IsArmAt G (routeW H a (s 2)) (s 2) P.p P.n k f m)
    (arm' : IsArmAt G (routeW H a (s 2)) (s 2) P.p P.n k' f' m') :
    ∃ t ≤ m, ∃ t' ≤ m', ∃ l l', l ≠ l' ∧
      IsArmAt G (routeW H a (s 2)) (s 2) P'.p P'.n l f t ∧
      IsArmAt G (routeW H a (s 2)) (s 2) P'.p P'.n l' f' t' := by
  have named := p4_named
  have wheel := noSplit_of_naming hyp
  have hub := noLoading_of_naming hyp
  have fP : Missed (s 2) (toBetween hyp ord P) := fun i hi adj => freeP ⟨i, hi, adj⟩
  have gap : GapArm G (outsideIn G H a) (s 2) (toBetween hyp ord P).p (toBetween hyp ord P).n
      k f m := (isArmAt_iff_gapArm hyp ord P).mp arm
  have gap' : GapArm G (outsideIn G H a) (s 2) (toBetween hyp ord P).p
      (toBetween hyp ord P).n k' f' m' := (isArmAt_iff_gapArm hyp ord P).mp arm'
  have two : TwoGaps (outsideIn G H a) (s 2) (toBetween hyp ord P) :=
    ⟨k, k', diff, ⟨f, m, gap⟩, ⟨f', m', gap'⟩⟩
  have main (el : Elementary (toBetween hyp ord P) (toBetween hyp ord P'))
      (apartGaps : ∀ t l t' l', t ≤ m → t' ≤ m' →
        GapArm G (outsideIn G H a) (s 2) (toBetween hyp ord P').p (toBetween hyp ord P').n
          l f t →
        GapArm G (outsideIn G H a) (s 2) (toBetween hyp ord P').p (toBetween hyp ord P').n
          l' f' t' → l ≠ l') :
      ∃ t ≤ m, ∃ t' ≤ m', ∃ l l', l ≠ l' ∧
        IsArmAt G (routeW H a (s 2)) (s 2) P'.p P'.n l f t ∧
        IsArmAt G (routeW H a (s 2)) (s 2) P'.p P'.n l' f' t' := by
    obtain ⟨_, _, step⟩ := double_moves ehf wheel hub (outsideIn G H a) a s cfg 0 1 2 named
      (toBetween hyp ord P) (toBetween hyp ord P') el fP two
    obtain ⟨t, tm, l, new⟩ := step k f m gap
    obtain ⟨t', tm', l', new'⟩ := step k' f' m' gap'
    exact ⟨t, tm, t', tm', l, l', apartGaps t l t' l' tm tm' new new',
      (isArmAt_iff_gapArm hyp ord P').mpr new, (isArmAt_iff_gapArm hyp ord P').mpr new'⟩
  obtain ⟨b, h, c, front | back⟩ := e
  · have move := p4_first (p4_cast_at (routeW_eq hyp ord) front)
    have ce := common_ends move.old move.newRun
    refine main ⟨_, _, _, move.old, move.newRun, ce.2.1, ce.2.2.1, ce.2.2.2,
      Or.inl move.edge⟩ ?_
    intro t l t' l' tm tm' new new'
    exact transferred_distinct ehf (rooted_pair G cfg named.1) move gap gap' diff tm tm'
      new new'
  · obtain ⟨p, q, edge⟩ := p4_last (p4_cast_at (routeW_eq hyp ord) back)
    have ce := common_ends p q
    refine main ⟨_, _, _, p, q, ce.2.1, ce.2.2.1, ce.2.2.2, Or.inr edge⟩ ?_
    intro t l t' l' tm tm' new new'
    have move := p4_reflected_junction p q ce.2.1 edge
    have kn := gap.gap
    have kn' := gap'.gap
    have ne := transferred_distinct ehf (rooted_pair G cfg (Ne.symm named.1)) move
      (reflected_arm _ gap) (reflected_arm _ gap') (p4_sub_ne kn kn' diff) tm tm'
      (reflected_arm _ new) (reflected_arm _ new')
    intro eq
    exact ne (by rw [eq])

end Cores

/-! ## The statements -/

/-- lem:route-lost (paper.tex 2298-2301) for a graph that is even-hole-free as a whole. -/
theorem routeLost_global : Global.routeLost := by
  intro V _ _ G _ H a x y z ehf hyp ord
  obtain ⟨s, e0, e1, e2, cfg⟩ := p4_frame hyp ord
  subst e0 e1 e2
  exact p4_lost ehf hyp ord cfg

/-- lem:route-uniform (paper.tex 2464-2467) for a graph that is even-hole-free as a whole. -/
theorem routeUniform_global : Global.routeUniform := by
  intro V _ _ G _ H a ehf hyp none x y z ord seed
  obtain ⟨s, e0, e1, e2, cfg⟩ := p4_frame hyp ord
  subst e0 e1 e2
  exact p4_uniform ehf hyp ord cfg none seed

/-- lem:route-first (paper.tex 2490-2493) for a graph that is even-hole-free as a whole. -/
theorem routeFirst_global : Global.routeFirst := by
  intro V _ _ G _ H a x y z ehf hyp ord
  obtain ⟨s, e0, e1, e2, cfg⟩ := p4_frame hyp ord
  subst e0 e1 e2
  exact p4_first_contacts ehf hyp ord cfg

/-- lem:route-loss (paper.tex 2515-2523) for a graph that is even-hole-free as a whole. -/
theorem routeLoss_global : Global.routeLoss := by
  intro V _ _ G _ H a x y z ehf hyp ord
  obtain ⟨s, e0, e1, e2, cfg⟩ := p4_frame hyp ord
  subst e0 e1 e2
  exact p4_loss ehf hyp ord cfg

/-- lem:route-end (paper.tex 2571-2574) for a graph that is even-hole-free as a whole. -/
theorem routeEnd_global : Global.routeEnd := by
  intro V _ _ G _ H a x y z ehf hyp ord
  obtain ⟨s, e0, e1, e2, cfg⟩ := p4_frame hyp ord
  subst e0 e1 e2
  exact p4_end ehf hyp ord cfg

/-- lem:route-double (paper.tex 2616-2619) for a graph that is even-hole-free as a whole. -/
theorem routeDouble_global : Global.routeDouble := by
  intro V _ _ G _ H a x y z ehf hyp ord
  obtain ⟨s, e0, e1, e2, cfg⟩ := p4_frame hyp ord
  subst e0 e1 e2
  exact p4_double ehf hyp ord cfg

end EHFPaper
