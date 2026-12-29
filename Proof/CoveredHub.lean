import Proof.OrderedGoal
/-! # The loaded-pyramid part of Lemma 4.5, with the paper's definitions -/
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFHub

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A pyramid in `J` with apex `a` and base `b₁ v b₃` whose constituent path
from `a` to `v` is the edge `a v`. The other two constituent paths are
`a = q₁ 0, …, q₁ n₁ = b₁` and `a = q₃ 0, …, q₃ n₃ = b₃`; both have length at
least two. The vertex `v` sees exactly `a`, `b₁` and `b₃` on them, and `b₁ b₃`
is the only edge between the two paths without `a`. -/
structure ShortPyramid (J : Finset V) (a b₁ v b₃ : V) where
  n₁ : ℕ
  q₁ : ℕ → V
  n₃ : ℕ
  q₃ : ℕ → V
  corner : v ∈ J
  path₁ : OnPath G J q₁ (n₁ + 1)
  path₃ : OnPath G J q₃ (n₃ + 1)
  first₁ : q₁ 0 = a
  last₁ : q₁ n₁ = b₁
  first₃ : q₃ 0 = a
  last₃ : q₃ n₃ = b₃
  long₁ : 2 ≤ n₁
  long₃ : 2 ≤ n₃
  off₁ : ∀ i ≤ n₁, v ≠ q₁ i ∧ (G.Adj v (q₁ i) ↔ i = 0 ∨ i = n₁)
  off₃ : ∀ j ≤ n₃, v ≠ q₃ j ∧ (G.Adj v (q₃ j) ↔ j = 0 ∨ j = n₃)
  apart : ∀ i, 1 ≤ i → i ≤ n₁ → ∀ j, 1 ≤ j → j ≤ n₃ →
    q₁ i ≠ q₃ j ∧ (G.Adj (q₁ i) (q₃ j) ↔ i = n₁ ∧ j = n₃)

/-- The path `g 0, …, g d` in `J` loads the pyramid `S` at its corner `v`.
It is disjoint from the pyramid. It is anticomplete to the path `q₃`, and
`g 0` is its only vertex adjacent to `v`. The vertex `g d` has a neighbor in
the interior of the path `q₁`, and no earlier vertex has a neighbor on `q₁`
other than `b₁`. Edges to `b₁` are not restricted. -/
structure Loads {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    (g : ℕ → V) (d : ℕ) : Prop where
  path : OnPath G J g (d + 1)
  fresh₁ : ∀ i ≤ d, ∀ j ≤ S.n₁, g i ≠ S.q₁ j
  clear₃ : ∀ i ≤ d, ∀ j ≤ S.n₃, g i ≠ S.q₃ j ∧ ¬ G.Adj (g i) (S.q₃ j)
  atCorner : ∀ i ≤ d, g i ≠ v ∧ (G.Adj v (g i) ↔ i = 0)
  touch : ∃ j, 1 ≤ j ∧ j < S.n₁ ∧ G.Adj (g d) (S.q₁ j)
  prior : ∀ i < d, ∀ j < S.n₁, ¬ G.Adj (g i) (S.q₁ j)

/-- The vertex `v` is a loaded pyramid corner of the subgraph induced by `J`.
Either long constituent path may play the role of `q₁`. -/
def LoadedCorner (J : Finset V) (v : V) : Prop :=
  ∃ (a b₁ b₃ : V) (S : ShortPyramid G J a b₁ v b₃) (g : ℕ → V) (d : ℕ), Loads G S g d

/-- The three neighbors of the apex in the order used by `Starts`. -/
def corners (x y z : V) (i : Fin 3) : V := if i = 0 then x else if i = 1 then y else z

/-- The sequence `g` with the vertex `v` placed in front. -/
def lead (v : V) (g : ℕ → V) : ℕ → V
  | 0 => v
  | j + 1 => g j

variable {G}
variable [DecidableRel G.Adj]

theorem lead_pos {v : V} {g : ℕ → V} {j : ℕ} (pos : 0 < j) : lead v g j = g (j - 1) := by
  rcases j with _ | j
  · omega
  · show g j = g (j + 1 - 1)
    rw [Nat.add_sub_cancel]

theorem onPath_prefix {J : Finset V} {p : ℕ → V} {n m : ℕ} (path : OnPath G J p n)
    (le : m ≤ n) : OnPath G J p m :=
  ⟨fun i hi => path.1 i (by omega), fun i j ij jm => path.2 i j ij (by omega)⟩

theorem onPath_reverse {J : Finset V} {p : ℕ → V} {n : ℕ} (path : OnPath G J p (n + 1)) :
    OnPath G J (fun i => p (n - i)) (n + 1) := by
  refine ⟨fun i hi => path.1 (n - i) (by omega), ?_⟩
  intro i j ij jn
  show p (n - i) ≠ p (n - j) ∧ (G.Adj (p (n - i)) (p (n - j)) ↔ i + 1 = j)
  obtain ⟨dist, edge⟩ := path.2 (n - j) (n - i) (by omega) (by omega)
  exact ⟨Ne.symm dist, (G.adj_comm _ _).trans (edge.trans (by omega))⟩

theorem lead_path {J : Finset V} {v : V} {g : ℕ → V} {m : ℕ} (hv : v ∈ J)
    (path : OnPath G J g m) (off : ∀ i < m, g i ≠ v ∧ (G.Adj v (g i) ↔ i = 0)) :
    OnPath G J (lead v g) (m + 1) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases i with _ | i
    · show v ∈ J
      exact hv
    · show g i ∈ J
      exact path.1 i (by omega)
  · intro i j ij jm
    rcases j with _ | j
    · omega
    · rcases i with _ | i
      · show v ≠ g j ∧ (G.Adj v (g j) ↔ 0 + 1 = j + 1)
        obtain ⟨dist, edge⟩ := off j (by omega)
        exact ⟨Ne.symm dist, edge.trans (by omega)⟩
      · show g i ≠ g j ∧ (G.Adj (g i) (g j) ↔ i + 1 + 1 = j + 1)
        obtain ⟨dist, edge⟩ := path.2 i j (by omega) (by omega)
        exact ⟨dist, edge.trans (by omega)⟩

theorem mem_rem {J : Finset V} {c z : V} (hz : z ∈ J) (ne : z ≠ c) (non : ¬ G.Adj c z) :
    z ∈ remaining G J {c} :=
  (mem_remaining G).mpr ⟨hz, fun u hu => by
    rw [Finset.mem_singleton.mp hu]
    exact ⟨ne, non⟩⟩

theorem region_along {R : Finset V} {x : V} {p : ℕ → V} {low high k : ℕ}
    (inside : ∀ i, low ≤ i → i ≤ high → p i ∈ R)
    (edges : ∀ i, low ≤ i → i < high → G.Adj (p i) (p (i + 1)))
    (lower : low ≤ k) (upper : k ≤ high) (start : p k ∈ region G R x) :
    ∀ i, low ≤ i → i ≤ high → p i ∈ region G R x := by
  have up : ∀ j, k + j ≤ high → p (k + j) ∈ region G R x := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.add_zero]
      exact start
    | succ j ih =>
      intro bound
      have step := edges (k + j) (by omega) (by omega)
      rw [show k + (j + 1) = k + j + 1 by omega]
      exact region_step G (ih (by omega)) (inside (k + j + 1) (by omega) (by omega)) step
  have down : ∀ j, low + j ≤ k → p (k - j) ∈ region G R x := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact start
    | succ j ih =>
      intro bound
      have step := edges (k - (j + 1)) (by omega) (by omega)
      rw [show k - (j + 1) + 1 = k - j by omega] at step
      exact region_step G (ih (by omega)) (inside (k - (j + 1)) (by omega) (by omega)) step.symm
  intro i lo hi
  rcases Nat.le_total k i with ki | ik
  · have h := up (i - k) (by omega)
    rw [show k + (i - k) = i by omega] at h
    exact h
  · have h := down (k - i) (by omega)
    rw [show k - (k - i) = i by omega] at h
    exact h

theorem apex_same {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃) :
    S.q₃ 0 = S.q₁ 0 :=
  S.first₃.trans S.first₁.symm

theorem rem_first {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ S.n₁) : S.q₁ i ∈ remaining G J {S.q₁ 0} := by
  obtain ⟨dist, edge⟩ := S.path₁.2 0 i (by omega) (by omega)
  refine mem_rem (S.path₁.1 i (by omega)) (Ne.symm dist) ?_
  intro adj
  have eq := edge.mp adj
  omega

theorem rem_third {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ S.n₃) : S.q₃ i ∈ remaining G J {S.q₁ 0} := by
  have same := apex_same S
  obtain ⟨dist, edge⟩ := S.path₃.2 0 i (by omega) (by omega)
  rw [same] at dist edge
  refine mem_rem (S.path₃.1 i (by omega)) (Ne.symm dist) ?_
  intro adj
  have eq := edge.mp adj
  omega

theorem first_tail_region {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ S.n₁) :
    S.q₁ t ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁) := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  exact region_along (p := S.q₁) (low := 2) (high := S.n₁) (k := S.n₁)
    (fun i li ih => rem_first S li ih)
    (fun i li ih => (S.path₁.2 i (i + 1) (by omega) (by omega)).2.mpr rfl) l1 le_rfl
    (region_self G (rem_first S l1 le_rfl)) t lo hi

theorem third_tail_region {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ S.n₃) :
    S.q₃ t ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁) := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  have l3 : 2 ≤ S.n₃ := S.long₃
  have base : S.q₃ S.n₃ ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁) :=
    region_step G (first_tail_region S l1 le_rfl) (rem_third S l3 le_rfl)
      ((S.apart S.n₁ (by omega) le_rfl S.n₃ (by omega) le_rfl).2.mpr ⟨rfl, rfl⟩)
  exact region_along (p := S.q₃) (low := 2) (high := S.n₃) (k := S.n₃)
    (fun i li ih => rem_third S li ih)
    (fun i li ih => (S.path₃.2 i (i + 1) (by omega) (by omega)).2.mpr rfl) l3 le_rfl
    base t lo hi

theorem load_reaches (ehf : EvenHoleFree G) {J : Finset V} {a b₁ v b₃ : V}
    (S : ShortPyramid G J a b₁ v b₃) {g : ℕ → V} {d : ℕ} (L : Loads G S g d) :
    ∃ i, i ≤ d ∧ ∃ t, 2 ≤ t ∧ t ≤ S.n₁ ∧ G.Adj (g i) (S.q₁ t) := by
  by_contra absent
  have l1 : 2 ≤ S.n₁ := S.long₁
  have same := apex_same S
  have far : ∀ i, i ≤ d → ∀ t, 2 ≤ t → t ≤ S.n₁ → ¬ G.Adj (g i) (S.q₁ t) :=
    fun i hi t lo ht adj => absent ⟨i, hi, t, lo, ht, adj⟩
  have last : G.Adj (g d) (S.q₁ 1) := by
    obtain ⟨j, lo, hj, adj⟩ := L.touch
    rcases Nat.lt_or_ge j 2 with small | big
    · have e : j = 1 := by omega
      rw [e] at adj
      exact adj
    · exact absurd adj (far d le_rfl j big (by omega))
  have contact : ∀ i, i ≤ d → ∀ t, t ≤ S.n₁ → (G.Adj (g i) (S.q₁ t) ↔ i = d ∧ t = 1) := by
    intro i hi t ht
    constructor
    · intro adj
      rcases Nat.lt_or_ge t 2 with small | big
      · rcases Nat.eq_zero_or_pos t with zero | pos
        · rw [zero, ← same] at adj
          exact absurd adj (L.clear₃ i hi 0 (Nat.zero_le _)).2
        · rcases Nat.lt_or_ge i d with before | after
          · exact absurd adj (L.prior i before t (by omega))
          · exact ⟨by omega, by omega⟩
      · exact absurd adj (far i hi t big ht)
    · intro h
      rw [h.1, h.2]
      exact last
  have right : OnPath G J (lead v g) (d + 1 + 1) :=
    lead_path S.corner L.path (fun i hi => L.atCorner i (by omega))
  have oddA : (1 + (d + 1)) % 2 = 1 := by
    have left : OnPath G J S.q₁ (1 + 1) := onPath_prefix S.path₁ (by omega)
    refine rail_cycle_odd ehf left right (by omega) ?_
    intro i hi j hj
    rcases j with _ | j
    · show S.q₁ i ≠ v ∧ (G.Adj (S.q₁ i) v ↔ (i = 0 ∧ 0 = 0) ∨ (i = 1 ∧ 0 = d + 1))
      obtain ⟨dist, edge⟩ := S.off₁ i (by omega)
      exact ⟨Ne.symm dist, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
    · show S.q₁ i ≠ g j ∧
        (G.Adj (S.q₁ i) (g j) ↔ (i = 0 ∧ j + 1 = 0) ∨ (i = 1 ∧ j + 1 = d + 1))
      exact ⟨Ne.symm (L.fresh₁ j (by omega) i (by omega)),
        (G.adj_comm _ _).trans ((contact j (by omega) i (by omega)).trans (by omega))⟩
  have oddB : (S.n₁ - 1 + (d + 1)) % 2 = 1 := by
    have left : OnPath G J (fun i => S.q₁ (S.n₁ - i)) (S.n₁ - 1 + 1) :=
      onPath_prefix (onPath_reverse S.path₁) (by omega)
    refine rail_cycle_odd ehf left right (by omega) ?_
    intro i hi j hj
    rcases j with _ | j
    · show S.q₁ (S.n₁ - i) ≠ v ∧
        (G.Adj (S.q₁ (S.n₁ - i)) v ↔ (i = 0 ∧ 0 = 0) ∨ (i = S.n₁ - 1 ∧ 0 = d + 1))
      obtain ⟨dist, edge⟩ := S.off₁ (S.n₁ - i) (by omega)
      exact ⟨Ne.symm dist, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
    · show S.q₁ (S.n₁ - i) ≠ g j ∧
        (G.Adj (S.q₁ (S.n₁ - i)) (g j) ↔
          (i = 0 ∧ j + 1 = 0) ∨ (i = S.n₁ - 1 ∧ j + 1 = d + 1))
      exact ⟨Ne.symm (L.fresh₁ j (by omega) (S.n₁ - i) (by omega)),
        (G.adj_comm _ _).trans
          ((contact j (by omega) (S.n₁ - i) (by omega)).trans (by omega))⟩
  have oddC : (S.n₁ + 0) % 2 = 1 := by
    have single : OnPath G J (fun _ : ℕ => v) (0 + 1) :=
      ⟨fun i hi => S.corner, fun i j ij j1 => by omega⟩
    refine rail_cycle_odd ehf S.path₁ single (by omega) ?_
    intro i hi j hj
    show S.q₁ i ≠ v ∧ (G.Adj (S.q₁ i) v ↔ (i = 0 ∧ j = 0) ∨ (i = S.n₁ ∧ j = 0))
    obtain ⟨dist, edge⟩ := S.off₁ i hi
    exact ⟨Ne.symm dist, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
  omega

theorem load_region (ehf : EvenHoleFree G) {J : Finset V} {a b₁ v b₃ : V}
    (S : ShortPyramid G J a b₁ v b₃) {g : ℕ → V} {d : ℕ} (L : Loads G S g d) :
    ∀ i, i < d + 1 → g i ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁) := by
  obtain ⟨k, kd, t, lo, ht, adj⟩ := load_reaches ehf S L
  have same := apex_same S
  have inside : ∀ i, 0 ≤ i → i ≤ d → g i ∈ remaining G J {S.q₁ 0} := by
    intro i _ hi
    have clear := (L.clear₃ i hi 0 (Nat.zero_le _)).2
    rw [same] at clear
    exact mem_rem (L.path.1 i (by omega)) (L.fresh₁ i hi 0 (Nat.zero_le _))
      (fun edge => clear edge.symm)
  have start : g k ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁) :=
    region_step G (first_tail_region S lo ht) (inside k (Nat.zero_le _) kd) adj.symm
  intro i hi
  exact region_along (p := g) (low := 0) (high := d) (k := k) inside
    (fun j _ lt => (L.path.2 j (j + 1) (by omega) (by omega)).2.mpr rfl)
    (Nat.zero_le _) kd start i (Nat.zero_le _) (by omega)

theorem route_path {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃) :
    OnPath G (insert v (insert (S.q₁ 1) (region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁))))
      (lead v (fun i => S.q₁ (S.n₁ - i))) (S.n₁ + 1) := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  have rev : OnPath G J (fun i => S.q₁ (S.n₁ - i)) S.n₁ :=
    onPath_prefix (onPath_reverse S.path₁) (by omega)
  refine lead_path (Finset.mem_insert_self _ _) ⟨?_, rev.2⟩ ?_
  · intro i hi
    show S.q₁ (S.n₁ - i) ∈
      insert v (insert (S.q₁ 1) (region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁)))
    rcases Nat.lt_or_ge (S.n₁ - i) 2 with small | big
    · have e : S.n₁ - i = 1 := by omega
      rw [e]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (first_tail_region S big (by omega)))
  · intro i hi
    show S.q₁ (S.n₁ - i) ≠ v ∧ (G.Adj v (S.q₁ (S.n₁ - i)) ↔ i = 0)
    obtain ⟨dist, edge⟩ := S.off₁ (S.n₁ - i) (by omega)
    exact ⟨Ne.symm dist, edge.trans (by omega)⟩

theorem route_last {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃) :
    lead v (fun i => S.q₁ (S.n₁ - i)) S.n₁ = S.q₁ 1 := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  have step : lead v (fun i => S.q₁ (S.n₁ - i)) S.n₁ = S.q₁ (S.n₁ - (S.n₁ - 1)) :=
    lead_pos (v := v) (g := fun i => S.q₁ (S.n₁ - i)) (j := S.n₁) (by omega)
  have e : S.n₁ - (S.n₁ - 1) = 1 := by omega
  rw [step, e]

theorem route_missed {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃) :
    ∀ t, t ≤ S.n₁ → ¬ G.Adj (S.q₃ 1) (lead v (fun i => S.q₁ (S.n₁ - i)) t) := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  have l3 : 2 ≤ S.n₃ := S.long₃
  intro t ht adj
  rcases t with _ | t
  · have edge : G.Adj (S.q₃ 1) v := adj
    have eq := (S.off₃ 1 (by omega)).2.mp edge.symm
    omega
  · have edge : G.Adj (S.q₃ 1) (S.q₁ (S.n₁ - t)) := adj
    have eq := (S.apart (S.n₁ - t) (by omega) (by omega) 1 le_rfl (by omega)).2.mp edge.symm
    omega

theorem pyramid_arm {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃) :
    GapArm G (region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁)) (S.q₃ 1)
      (lead v (fun i => S.q₁ (S.n₁ - i))) S.n₁ 0 (fun j => S.q₃ (j + 2)) (S.n₃ - 2) := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  have l3 : 2 ≤ S.n₃ := S.long₃
  refine ⟨⟨?_, ?_⟩, ?_, by omega, ?_, ?_⟩
  · intro j hj
    show S.q₃ (j + 2) ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁)
    exact third_tail_region S (by omega) (by omega)
  · intro i j ij jm
    show S.q₃ (i + 2) ≠ S.q₃ (j + 2) ∧ (G.Adj (S.q₃ (i + 2)) (S.q₃ (j + 2)) ↔ i + 1 = j)
    obtain ⟨dist, edge⟩ := S.path₃.2 (i + 2) (j + 2) (by omega) (by omega)
    exact ⟨dist, edge.trans (by omega)⟩
  · intro j hj
    show G.Adj (S.q₃ 1) (S.q₃ (j + 2)) ↔ j = 0
    exact (S.path₃.2 1 (j + 2) (by omega) (by omega)).2.trans (by omega)
  · intro j hj i hi
    rcases i with _ | i
    · show S.q₃ (j + 2) ≠ v
      exact Ne.symm (S.off₃ (j + 2) (by omega)).1
    · show S.q₃ (j + 2) ≠ S.q₁ (S.n₁ - i)
      exact Ne.symm
        (S.apart (S.n₁ - i) (by omega) (by omega) (j + 2) (by omega) (by omega)).1
  · intro j hj i hi
    rcases i with _ | i
    · show G.Adj (S.q₃ (j + 2)) v ↔ j = S.n₃ - 2 ∧ (0 = 0 ∨ 0 = 0 + 1)
      exact (G.adj_comm _ _).trans ((S.off₃ (j + 2) (by omega)).2.trans (by omega))
    · show G.Adj (S.q₃ (j + 2)) (S.q₁ (S.n₁ - i)) ↔
        j = S.n₃ - 2 ∧ (i + 1 = 0 ∨ i + 1 = 0 + 1)
      exact (G.adj_comm _ _).trans
        ((S.apart (S.n₁ - i) (by omega) (by omega) (j + 2) (by omega) (by omega)).2.trans
          (by omega))

theorem pyramid_starts {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃) :
    Starts G J (region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁)) (S.q₁ 0)
      (corners v (S.q₁ 1) (S.q₃ 1)) := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  have l3 : 2 ≤ S.n₃ := S.long₃
  have same := apex_same S
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have near0 : v ∈ J ∧ G.Adj (S.q₁ 0) v ∧
      ∃ x ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁), G.Adj v x :=
    ⟨S.corner, ((S.off₁ 0 (Nat.zero_le _)).2.mpr (Or.inl rfl)).symm, S.q₁ S.n₁,
      first_tail_region S l1 le_rfl, (S.off₁ S.n₁ le_rfl).2.mpr (Or.inr rfl)⟩
  have near1 : S.q₁ 1 ∈ J ∧ G.Adj (S.q₁ 0) (S.q₁ 1) ∧
      ∃ x ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁), G.Adj (S.q₁ 1) x :=
    ⟨S.path₁.1 1 (by omega), (S.path₁.2 0 1 (by omega) (by omega)).2.mpr rfl, S.q₁ 2,
      first_tail_region S le_rfl l1, (S.path₁.2 1 2 (by omega) (by omega)).2.mpr rfl⟩
  have near2 : S.q₃ 1 ∈ J ∧ G.Adj (S.q₁ 0) (S.q₃ 1) ∧
      ∃ x ∈ region G (remaining G J {S.q₁ 0}) (S.q₁ S.n₁), G.Adj (S.q₃ 1) x := by
    have edge : G.Adj (S.q₃ 0) (S.q₃ 1) := (S.path₃.2 0 1 (by omega) (by omega)).2.mpr rfl
    rw [same] at edge
    exact ⟨S.path₃.1 1 (by omega), edge, S.q₃ 2, third_tail_region S le_rfl l3,
      (S.path₃.2 1 2 (by omega) (by omega)).2.mpr rfl⟩
  have s01 : v ≠ S.q₁ 1 ∧ ¬ G.Adj v (S.q₁ 1) := by
    obtain ⟨dist, edge⟩ := S.off₁ 1 (by omega)
    refine ⟨dist, ?_⟩
    intro adj
    have eq := edge.mp adj
    omega
  have s02 : v ≠ S.q₃ 1 ∧ ¬ G.Adj v (S.q₃ 1) := by
    obtain ⟨dist, edge⟩ := S.off₃ 1 (by omega)
    refine ⟨dist, ?_⟩
    intro adj
    have eq := edge.mp adj
    omega
  have s12 : S.q₁ 1 ≠ S.q₃ 1 ∧ ¬ G.Adj (S.q₁ 1) (S.q₃ 1) := by
    obtain ⟨dist, edge⟩ := S.apart 1 le_rfl (by omega) 1 le_rfl (by omega)
    refine ⟨dist, ?_⟩
    intro adj
    have eq := edge.mp adj
    omega
  refine ⟨S.path₁.1 0 (by omega), region_piece G (rem_first S l1 le_rfl), ?_, ?_⟩
  · intro i
    rcases cases3 i with rfl | rfl | rfl
    · exact near0
    · exact near1
    · exact near2
  · intro i j ne
    rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl
    · exact False.elim (ne rfl)
    · exact s01
    · exact s02
    · exact ⟨Ne.symm s01.1, fun adj => s01.2 adj.symm⟩
    · exact False.elim (ne rfl)
    · exact s12
    · exact ⟨Ne.symm s02.1, fun adj => s02.2 adj.symm⟩
    · exact ⟨Ne.symm s12.1, fun adj => s12.2 adj.symm⟩
    · exact False.elim (ne rfl)

theorem load_disjoint {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    {g : ℕ → V} {d : ℕ} (L : Loads G S g d) :
    ∀ i, i ≤ d → ∀ j, j ≤ S.n₁ → g i ≠ lead v (fun i => S.q₁ (S.n₁ - i)) j := by
  intro i hi j hj
  rcases j with _ | j
  · show g i ≠ v
    exact (L.atCorner i hi).1
  · show g i ≠ S.q₁ (S.n₁ - j)
    exact L.fresh₁ i hi (S.n₁ - j) (by omega)

theorem load_touch {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    {g : ℕ → V} {d : ℕ} (L : Loads G S g d) :
    ∃ j, 2 ≤ j ∧ j ≤ S.n₁ ∧ G.Adj (g d) (lead v (fun i => S.q₁ (S.n₁ - i)) j) := by
  obtain ⟨t, lo, ht, adj⟩ := L.touch
  refine ⟨S.n₁ - t + 1, by omega, by omega, ?_⟩
  show G.Adj (g d) (S.q₁ (S.n₁ - (S.n₁ - t)))
  have e : S.n₁ - (S.n₁ - t) = t := by omega
  rw [e]
  exact adj

theorem load_prior {J : Finset V} {a b₁ v b₃ : V} (S : ShortPyramid G J a b₁ v b₃)
    {g : ℕ → V} {d : ℕ} (L : Loads G S g d) :
    ∀ i, i < d → ∀ j, 2 ≤ j → j ≤ S.n₁ →
      ¬ G.Adj (g i) (lead v (fun i => S.q₁ (S.n₁ - i)) j) := by
  intro i hi j lo hj adj
  rcases j with _ | j
  · omega
  · have edge : G.Adj (g i) (S.q₁ (S.n₁ - j)) := adj
    exact L.prior i hi (S.n₁ - j) (by omega) edge

theorem rooted (excluded : LoadingAtCovered G) {H D : Finset V} {a x y z : V}
    (cfg : Starts G H D a (corners x y z)) (covered : Covered G H x)
    (P : Between G D x y) (long : 2 ≤ P.n) (miss : Missed z P)
    {f : ℕ → V} {m : ℕ} (arm : GapArm G D z P.p P.n 0 f m)
    {g : ℕ → V} {d : ℕ} (load : Load z P f m g d) : False :=
  excluded H D a (corners x y z) cfg 0 1 2 ⟨by decide, by decide, by decide⟩ covered
    P long miss f m arm g d load

theorem bridge (ehf : EvenHoleFree G) {H : Finset V} {a b₁ v b₃ : V}
    (covered : Covered G H v) (S : ShortPyramid G H a b₁ v b₃) {g : ℕ → V} {d : ℕ}
    (L : Loads G S g d) : False := by
  have l1 : 2 ≤ S.n₁ := S.long₁
  have l3 : 2 ≤ S.n₃ := S.long₃
  let P : Between G (region G (remaining G H {S.q₁ 0}) (S.q₁ S.n₁)) v (S.q₁ 1) :=
    ⟨S.n₁, lead v (fun i => S.q₁ (S.n₁ - i)), route_path S, rfl, route_last S⟩
  have load : Load (S.q₃ 1) P (fun j => S.q₃ (j + 2)) (S.n₃ - 2) g d :=
    ⟨⟨load_region ehf S L, L.path.2⟩, load_disjoint S L,
      fun i hi adj => (L.clear₃ i hi 1 (by omega)).2 adj.symm,
      fun i hi j hj => L.clear₃ i hi (j + 2) (by omega),
      fun i hi => (L.atCorner i hi).2, load_touch S L, load_prior S L⟩
  exact rooted (covered_loading_excluded ehf) (pyramid_starts S) covered P l1
    (route_missed S) (pyramid_arm S) load

/-- Loaded-pyramid part of Lemma 4.5: in an even-hole-free graph, a vertex
that is covered in `H` is not a loaded pyramid corner of the subgraph induced
by `H`. -/
theorem covered_not_loadedCorner (ehf : EvenHoleFree G) {H : Finset V} {v : V}
    (covered : Covered G H v) : ¬ LoadedCorner G H v := by
  intro loaded
  unfold LoadedCorner at loaded
  obtain ⟨a, b₁, b₃, S, g, d, L⟩ := loaded
  exact bridge ehf covered S L

/-- The form used in the paper: a vertex covered in `G` is not a loaded
pyramid corner of `G`. -/
theorem covered_not_loadedCorner_univ (ehf : EvenHoleFree G) {v : V}
    (covered : Covered G Finset.univ v) : ¬ LoadedCorner G Finset.univ v :=
  covered_not_loadedCorner ehf covered

/-- A loaded pyramid of an induced subgraph is a loaded pyramid of every
larger induced subgraph. -/
theorem LoadedCorner.mono {W H : Finset V} {v : V} (sub : W ⊆ H)
    (loaded : LoadedCorner G W v) : LoadedCorner G H v := by
  unfold LoadedCorner at loaded ⊢
  obtain ⟨a, b₁, b₃, S, g, d, L⟩ := loaded
  let T : ShortPyramid G H a b₁ v b₃ :=
    { n₁ := S.n₁,
      q₁ := S.q₁,
      n₃ := S.n₃,
      q₃ := S.q₃,
      corner := sub S.corner,
      path₁ := ⟨fun i hi => sub (S.path₁.1 i hi), S.path₁.2⟩,
      path₃ := ⟨fun i hi => sub (S.path₃.1 i hi), S.path₃.2⟩,
      first₁ := S.first₁,
      last₁ := S.last₁,
      first₃ := S.first₃,
      last₃ := S.last₃,
      long₁ := S.long₁,
      long₃ := S.long₃,
      off₁ := S.off₁,
      off₃ := S.off₃,
      apart := S.apart }
  have loads : Loads G T g d :=
    ⟨⟨fun i hi => sub (L.path.1 i hi), L.path.2⟩, L.fresh₁, L.clear₃, L.atCorner, L.touch,
      L.prior⟩
  exact ⟨a, b₁, b₃, T, g, d, loads⟩

/-- Second sentence of Lemma 4.5, loaded-pyramid part: if every vertex of `U`
is covered in `H`, then no vertex of a subset `W` of `U` is a loaded pyramid
corner of the subgraph induced by `W`. -/
theorem no_loadedCorner_on_subset (ehf : EvenHoleFree G) {H U W : Finset V}
    (cover : ∀ z ∈ U, Covered G H z) (sub : W ⊆ U) :
    ∀ v ∈ W, ¬ LoadedCorner G W v := by
  intro v hv loaded
  have wh : W ⊆ H := fun z hz => (cover z (sub hz)).1
  exact covered_not_loadedCorner ehf (cover v (sub hv)) (LoadedCorner.mono wh loaded)

end EHFHub
