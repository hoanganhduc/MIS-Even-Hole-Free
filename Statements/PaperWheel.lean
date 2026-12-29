import Statements.PaperStatements

/-!
# Wheels and hubs: Lemmas 4.3-4.5 and the two cited results they use

Proofs of `Cited.chudnovskySeymour`, `Statement.wheelParityA`, `Statement.wheelParityB`,
`Statement.wheel`, `Cited.properWheel`, `Statement.noHub`, `Statement.noHubSubset`.
Auxiliary lemmas are in namespace `EHFPaper.Wheel`. Four lemmas of `OrderedGoal`
(`split_arc`, `no_three_on_route`, `no_three_rim`, `five_marks`) are copied with the wheel
hypothesis restricted to one vertex.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace EHFPaper

namespace Wheel

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- The stable-triple exclusion of `NoSplitTriple` (OrderedGoal 6153) at the single vertex `z`. -/
def SplitFree {V : Type*} (G : SimpleGraph V) (J : Finset V) (z : V) : Prop :=
  ∀ (a b : V) (C D : Finset V) (P : LinkPath G a b C) (Q : LinkPath G a b D),
    Far G C D → (∀ h ≤ P.n, P.p h ∈ J) → (∀ h ≤ Q.n, Q.p h ∈ J) →
    (∀ h ≤ P.n, z ≠ P.p h) → (∀ h ≤ Q.n, z ≠ Q.p h) →
    ∀ l r i, 0 < l → l+2 ≤ r → r < P.n → 0 < i → i < Q.n →
      G.Adj z (P.p l) → G.Adj z (P.p r) → G.Adj z (Q.p i) → False

/-- The positions of the neighbors of `a` on the cycle `p 0, …, p (n-1)`. -/
def contacts {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ → V) (n : ℕ) (a : V) :
    Finset ℕ :=
  (Finset.range n).filter (fun t => G.Adj a (p t))

section Rims

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W : Finset V} {p : ℕ → V} {n : ℕ}

theorem mem_contacts {a : V} {t : ℕ} : t ∈ contacts G p n a ↔ t < n ∧ G.Adj a (p t) := by
  unfold contacts
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_rim {c u : V} :
    u ∈ rimNeighbors G p n c ↔ ∃ i < n, p i = u ∧ G.Adj c u := by
  unfold rimNeighbors
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, adj⟩
    exact ⟨i, Finset.mem_range.mp hi, rfl, adj⟩
  · rintro ⟨i, hi, rfl, adj⟩
    exact ⟨⟨i, Finset.mem_range.mpr hi, rfl⟩, adj⟩

theorem card_rim (rim : Rim G W p n) (a : V) :
    (rimNeighbors G p n a).card = (contacts G p n a).card := by
  unfold rimNeighbors contacts
  rw [Finset.filter_image]
  apply Finset.card_image_of_injOn
  intro s hs t ht eq
  have hs' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1
  have ht' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
  by_contra ne
  exact rim.distinct hs' ht' ne eq

/-- The same cycle, started at position `i`. -/
theorem rim_rotate {i : ℕ} (rim : Rim G W p n) (hi : i < n) :
    ∃ q, Rim G W q n ∧ (∀ t, i+t < n → q t = p (i+t)) ∧
      ∀ t, n ≤ i+t → q t = p (i+t-n) := by
  let q (t : ℕ) := p (if i+t < n then i+t else i+t-n)
  have front (t : ℕ) (ht : i+t < n) : q t = p (i+t) := by
    simp only [q, if_pos ht]
  have back (t : ℕ) (ht : ¬ i+t < n) : q t = p (i+t-n) := by
    simp only [q, if_neg ht]
  refine ⟨q, ⟨rim.long, ?_, ?_⟩, front, fun t ht => back t (by omega)⟩
  · intro t tn
    by_cases h : i+t < n
    · rw [front t h]
      exact rim.inside _ h
    · rw [back t h]
      exact rim.inside _ (by omega)
  · intro s t st tn
    by_cases ht : i+t < n
    · rw [front s (by omega), front t ht]
      obtain ⟨ne, edge⟩ := rim.pair (i+s) (i+t) (by omega) ht
      exact ⟨ne, edge.trans (by omega)⟩
    by_cases hs : i+s < n
    · rw [front s hs, back t ht]
      obtain ⟨ne, edge⟩ := rim.pair (i+t-n) (i+s) (by omega) hs
      exact ⟨Ne.symm ne, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
    · rw [back s hs, back t ht]
      obtain ⟨ne, edge⟩ := rim.pair (i+s-n) (i+t-n) (by omega) (by omega)
      exact ⟨ne, edge.trans (by omega)⟩

/-- A hole of an even-hole-free graph has odd length. -/
theorem rim_odd (ehf : EvenHoleFree G) (rim : Rim G W p n) : n % 2 = 1 := by
  by_contra even
  exact (evenHoleFree_iff G).mp ehf p n ⟨rim.long, fun _ _ => Finset.mem_univ _, rim.pair⟩
    (Nat.even_iff.mpr (by omega))

/-- Two consecutive neighbors of `a` on a hole, at positions `i < j` that are not the two ends
of the closing edge, are at odd distance along the hole. -/
theorem rim_gap_odd (ehf : EvenHoleFree G) (rim : Rim G W p n) {a : V}
    (off : ∀ t < n, a ≠ p t) {i j : ℕ} (ij : i < j) (jn : j < n)
    (notWrap : ¬ (i = 0 ∧ j + 1 = n))
    (ai : G.Adj a (p i)) (aj : G.Adj a (p j))
    (miss : ∀ t, i < t → t < j → ¬ G.Adj a (p t)) : (j - i) % 2 = 1 := by
  by_contra fail
  let g (t : ℕ) := p (i+t)
  refine not_noEvenHoleThrough_of_path G a g (j-i) (by omega) (Nat.even_iff.mpr (by omega))
    ?_ ?_ ?_ ai ?_ ?_ (noEvenHoleThrough_of_evenHoleFree G ehf a)
  · intro t ht
    exact (rim.pair (i+t) (i+(t+1)) (by omega) (by omega)).2.mpr (Or.inl (by omega))
  · intro s t hs ht eq
    rcases Nat.lt_trichotomy s t with lt | same | gt
    · exact False.elim ((rim.pair (i+s) (i+t) (by omega) (by omega)).1 eq)
    · exact same
    · exact False.elim ((rim.pair (i+t) (i+s) (by omega) (by omega)).1 eq.symm)
  · intro s t gap ht edge
    have := (rim.pair (i+s) (i+t) (by omega) (by omega)).2.mp edge
    omega
  · change G.Adj a (p (i+(j-i)))
    rw [show i+(j-i) = j by omega]
    exact aj
  · intro t pos ht
    change p (i+t) ≠ a ∧ ¬ G.Adj a (p (i+t))
    exact ⟨fun eq => off (i+t) (by omega) eq.symm, miss (i+t) (by omega) (by omega)⟩

/-- The gap that passes through the closing edge: from position `j` forward to position `i`. -/
theorem rim_wrap_gap_odd (ehf : EvenHoleFree G) (rim : Rim G W p n) {a : V}
    (off : ∀ t < n, a ≠ p t) {i j : ℕ} (ij : i < j) (jn : j < n) (apart : i + 1 ≠ j)
    (ai : G.Adj a (p i)) (aj : G.Adj a (p j))
    (missHigh : ∀ t, j < t → t < n → ¬ G.Adj a (p t))
    (missLow : ∀ t, t < i → ¬ G.Adj a (p t)) : (n - j + i) % 2 = 1 := by
  obtain ⟨q, rot, front, back⟩ := rim_rotate rim jn
  have off' : ∀ t < n, a ≠ q t := by
    intro t ht
    by_cases h : j+t < n
    · rw [front t h]
      exact off _ h
    · rw [back t (by omega)]
      exact off _ (by omega)
  have gap := rim_gap_odd ehf rot off' (i := 0) (j := n-j+i) (by omega) (by omega) (by omega)
    (by rw [front 0 (by omega)]; exact aj)
    (by rw [back (n-j+i) (by omega), show j+(n-j+i)-n = i by omega]; exact ai)
    (by
      intro t pos ht
      by_cases h : j+t < n
      · rw [front t h]
        exact missHigh _ (by omega) h
      · rw [back t (by omega)]
        exact missLow _ (by omega))
  omega

/-- In an even-hole-free graph, a vertex off a hole with at least three neighbors on it has an
odd number of neighbors on it. -/
theorem contacts_parity (ehf : EvenHoleFree G) (rim : Rim G W p n) {a : V}
    (off : ∀ t < n, a ≠ p t) (three : 3 ≤ (contacts G p n a).card) :
    (contacts G p n a).card % 2 = 1 := by
  let N := contacts G p n a
  have ne : N.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega : 0 < 3) three)
  let m := N.min' ne
  let M := N.max' ne
  have mN : m ∈ N := N.min'_mem ne
  have MN : M ∈ N := N.max'_mem ne
  have pos : 3 ≤ N.card := three
  have low (t : ℕ) (ht : t ∈ N) : m ≤ t := N.min'_le t ht
  have high (t : ℕ) (ht : t ∈ N) : t ≤ M := N.le_max' t ht
  have small (i j : ℕ) (only : ∀ t ∈ N, t = i ∨ t = j) : False := by
    have sub : N ⊆ {i, j} := by
      intro t ht
      rcases only t ht with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have c1 := Finset.card_le_card sub
    have c2 : ({i, j} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have key : ∀ j, j ∈ N → (j - m) % 2 = (N.filter (fun t => t < j)).card % 2 := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih hj
    by_cases first : j = m
    · have empty : N.filter (fun t => t < j) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro t ht lt
        have := low t ht
        omega
      rw [empty, Finset.card_empty, first]
      omega
    · have mj := low j hj
      let B := N.filter (fun t => t < j)
      have bne : B.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨mN, by omega⟩⟩
      let i := B.max' bne
      have iB : i ∈ B := B.max'_mem bne
      obtain ⟨iN, ij⟩ := Finset.mem_filter.mp iB
      have top (t : ℕ) (ht : t ∈ N) (lt : t < j) : t ≤ i :=
        B.le_max' t (Finset.mem_filter.mpr ⟨ht, lt⟩)
      have split : B = insert i (N.filter (fun t => t < i)) := by
        ext t
        constructor
        · intro h
          obtain ⟨ht, lt⟩ := Finset.mem_filter.mp h
          have := top t ht lt
          by_cases e : t = i
          · rw [e]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, by omega⟩)
        · intro h
          rcases Finset.mem_insert.mp h with e | h'
          · rw [e]; exact iB
          · obtain ⟨ht, lt⟩ := Finset.mem_filter.mp h'
            exact Finset.mem_filter.mpr ⟨ht, by omega⟩
      have fresh : i ∉ N.filter (fun t => t < i) := by
        intro h
        have := (Finset.mem_filter.mp h).2
        omega
      have count : B.card = (N.filter (fun t => t < i)).card + 1 := by
        rw [split, Finset.card_insert_of_notMem fresh]
      obtain ⟨jn, aj⟩ := mem_contacts.mp hj
      obtain ⟨_, ai⟩ := mem_contacts.mp iN
      have gap := rim_gap_odd ehf rim off ij jn
        (by
          rintro ⟨i0, jlast⟩
          apply small i j
          intro t ht
          have tn := (mem_contacts.mp ht).1
          by_cases lt : t < j
          · have := top t ht lt
            exact Or.inl (by omega)
          · exact Or.inr (by omega))
        ai aj
        (by
          intro t it tj adj
          have := top t (mem_contacts.mpr ⟨by omega, adj⟩) tj
          omega)
      have prev := ih i ij iN
      have mi := low i iN
      change (j - m) % 2 = B.card % 2
      omega
  obtain ⟨Mn, aM⟩ := mem_contacts.mp MN
  obtain ⟨_, am⟩ := mem_contacts.mp mN
  have mM : m < M := by
    by_contra h
    apply small m m
    intro t ht
    have := low t ht
    have := high t ht
    exact Or.inl (by omega)
  have wrap := rim_wrap_gap_odd ehf rim off mM Mn
    (by
      intro e
      apply small m M
      intro t ht
      have := low t ht
      have := high t ht
      omega)
    am aM
    (by
      intro t Mt tn adj
      have := high t (mem_contacts.mpr ⟨tn, adj⟩)
      omega)
    (by
      intro t tm adj
      have := low t (mem_contacts.mpr ⟨by omega, adj⟩)
      omega)
  have last := key M MN
  have rest : N.filter (fun t => t < M) = N.erase M := by
    ext t
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ht, lt⟩
      exact ⟨by omega, ht⟩
    · rintro ⟨neq, ht⟩
      have := high t ht
      exact ⟨ht, by omega⟩
  rw [rest, Finset.card_erase_of_mem MN] at last
  have odd := rim_odd ehf rim
  change N.card % 2 = 1
  omega

/-- No even wheel in an even-hole-free graph. -/
theorem no_evenWheel (ehf : EvenHoleFree G) {J : Finset V} {c : V}
    (wheel : IsEvenWheel G J p n c) : False := by
  obtain ⟨⟨rim, _, off, three⟩, even⟩ := wheel
  rw [card_rim rim c] at three even
  have odd := contacts_parity ehf rim off three
  have := Nat.even_iff.mp even
  omega

/-- If `x` has exactly the two neighbors `p i`, `p j` on a hole of an even-hole-free graph,
then they are adjacent. -/
theorem two_contacts (ehf : EvenHoleFree G) (rim : Rim G W p n) {x : V}
    (off : ∀ t < n, x ≠ p t) {i j : ℕ} (ij : i < j) (jn : j < n)
    (xi : G.Adj x (p i)) (xj : G.Adj x (p j))
    (only : ∀ t < n, G.Adj x (p t) → t = i ∨ t = j) : G.Adj (p i) (p j) := by
  by_contra non
  have shape := mt (rim.pair i j ij jn).2.mpr non
  have g1 := rim_gap_odd ehf rim off ij jn (by omega) xi xj
    (by
      intro t it tj adj
      have := only t (by omega) adj
      omega)
  have g2 := rim_wrap_gap_odd ehf rim off ij jn (by omega) xi xj
    (by
      intro t jt tn adj
      have := only t tn adj
      omega)
    (by
      intro t ti adj
      have := only t (by omega) adj
      omega)
  have odd := rim_odd ehf rim
  omega

/-- A set of natural numbers with at least `m` elements contains an increasing sequence of
length `m`. -/
theorem exists_sorted (N : Finset ℕ) (m : ℕ) (h : m ≤ N.card) :
    ∃ f : ℕ → ℕ, (∀ t < m, f t ∈ N) ∧ ∀ s t, s < t → t < m → f s < f t := by
  let e := N.orderEmbOfFin rfl
  refine ⟨fun t => if ht : t < N.card then e ⟨t, ht⟩ else 0, ?_, ?_⟩
  · intro t ht
    have lt : t < N.card := by omega
    show (if ht : t < N.card then e ⟨t, ht⟩ else 0) ∈ N
    rw [dif_pos lt]
    exact N.orderEmbOfFin_mem rfl _
  · intro s t st tm
    have hs : s < N.card := by omega
    have ht : t < N.card := by omega
    show (if h : s < N.card then e ⟨s, h⟩ else 0) < (if h : t < N.card then e ⟨t, h⟩ else 0)
    rw [dif_pos hs, dif_pos ht]
    exact e.strictMono (Fin.mk_lt_mk.mpr st)

end Rims

/-! ### Copies of four lemmas of OrderedGoal with the hypothesis at one vertex -/

section CopyRoute

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J W : Finset V} {x y a z : V}

/-- Copy of the private `EHFAvoidance.split_arc` (OrderedGoal 8865). -/
theorem split_arc_copy (root : Rooted G J W x y a) (P : Route G W x y)
    {j : ℕ} (lo : 2 ≤ j) (hi : j+2 ≤ P.n) :
    ∃ (C : Finset V) (L : LinkPath G (P.p (j-1)) (P.p (j+1)) C),
      Far G C {P.p j} ∧ L.n = P.n ∧ (∀ t < j, L.p t = P.p (j-1-t)) ∧
      L.p j = a ∧ ∀ t, j < t → L.p t = P.p (P.n+j+1-t) := by
  let p (t : ℕ) := if t < j then P.p (j-1-t) else if t = j then a else P.p (P.n+j+1-t)
  have left (t : ℕ) (ht : t < j) : p t = P.p (j-1-t) := if_pos ht
  have mid : p j = a := by simp [p]
  have right (t : ℕ) (ht : j < t) : p t = P.p (P.n+j+1-t) := by
    simp only [p, if_neg (show ¬ t < j by omega), if_neg (show t ≠ j by omega)]
  have first : p 0 = P.p (j-1) := by rw [left 0 (by omega), Nat.sub_zero]
  have last : p P.n = P.p (j+1) := by
    rw [right P.n (by omega), show P.n+j+1-P.n = j+1 by omega]
  have pair (s t : ℕ) (st : s < t) (tn : t ≤ P.n) :
      p s ≠ p t ∧ (G.Adj (p s) (p t) ↔ s+1 = t) := by
    by_cases early : t < j
    · rw [left s (by omega), left t early]
      obtain ⟨ne, edge⟩ := P.path.2 (j-1-t) (j-1-s) (by omega) (by omega)
      exact ⟨Ne.symm ne, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
    by_cases late : j < s
    · rw [right s late, right t (by omega)]
      obtain ⟨ne, edge⟩ := P.path.2 (P.n+j+1-t) (P.n+j+1-s) (by omega) (by omega)
      exact ⟨Ne.symm ne, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
    by_cases endA : t = j
    · rw [left s (by omega), endA, mid]
      obtain ⟨ne, edge⟩ := root_edges root P (j-1-s) (by omega)
      exact ⟨ne, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
    by_cases startA : s = j
    · rw [startA, mid, right t (by omega)]
      obtain ⟨ne, edge⟩ := root_edges root P (P.n+j+1-t) (by omega)
      exact ⟨Ne.symm ne, edge.trans (by omega)⟩
    · rw [left s (by omega), right t (by omega)]
      obtain ⟨ne, edge⟩ := P.path.2 (j-1-s) (P.n+j+1-t) (by omega) (by omega)
      exact ⟨ne, edge.trans (by omega)⟩
  let C := pathPortion p 1 P.n
  have inner (t : ℕ) (pos : 0 < t) (bound : t < P.n) : p t ∈ C :=
    mem_pathPortion.mpr ⟨t, pos, bound, rfl⟩
  have apart : Far G C {P.p j} := by
    intro c hc d hd
    obtain ⟨t, pos, bound, rfl⟩ := mem_pathPortion.mp hc
    rw [Finset.mem_singleton.mp hd]
    rcases Nat.lt_trichotomy t j with lt | eq | gt
    · rw [left t lt]
      obtain ⟨ne, edge⟩ := P.path.2 (j-1-t) j (by omega) (by omega)
      exact ⟨ne, fun e => by have := edge.mp e; omega⟩
    · rw [eq, mid]
      obtain ⟨ne, edge⟩ := root_edges root P j (by omega)
      exact ⟨Ne.symm ne, fun e => by have := edge.mp e; omega⟩
    · rw [right t gt]
      obtain ⟨ne, edge⟩ := P.path.2 j (P.n+j+1-t) (by omega) (by omega)
      exact ⟨Ne.symm ne, fun e => by have := edge.mp e.symm; omega⟩
  exact ⟨C, ⟨P.n, p, by omega, first, last, inner, pair⟩, apart, rfl, left, mid, right⟩

/-- Copy of `EHFAvoidance.no_three_on_route` (OrderedGoal 8918) with the exclusion at `z` only. -/
theorem no_three_on_route_at (wheel : SplitFree G J z) (root : Rooted G J W x y a)
    (P : Route G W x y) (zj : z ∈ J) (za : z ≠ a) (out : z ∉ vertices P)
    {i j k : ℕ} (ij : i+2 ≤ j) (jk : j+2 ≤ k) (kn : k ≤ P.n)
    (zi : G.Adj z (P.p i)) (zj' : G.Adj z (P.p j)) (zk : G.Adj z (P.p k)) : False := by
  obtain ⟨C, L, apart, len, left, mid, right⟩ :=
    split_arc_copy root P (j := j) (by omega) (by omega)
  let q (t : ℕ) := P.p (j-1+t)
  have center : q 1 = P.p j := congrArg P.p (show j-1+1 = j by omega)
  have inside (t : ℕ) (pos : 0 < t) (bound : t < 2) : q t ∈ ({P.p j} : Finset V) :=
    Finset.mem_singleton.mpr ((congrArg q (show t = 1 by omega)).trans center)
  have pair (s t : ℕ) (st : s < t) (bound : t ≤ 2) :
      q s ≠ q t ∧ (G.Adj (q s) (q t) ↔ s+1 = t) := by
    obtain ⟨ne, edge⟩ := P.path.2 (j-1+s) (j-1+t) (by omega) (by omega)
    exact ⟨ne, edge.trans (by omega)⟩
  let S : LinkPath G (P.p (j-1)) (P.p (j+1)) {P.p j} :=
    ⟨2, q, le_rfl, rfl, congrArg P.p (show j-1+2 = j+1 by omega), inside, pair⟩
  have old (t : ℕ) (ht : t ≤ P.n) : P.p t ∈ J ∧ z ≠ P.p t :=
    ⟨root.inside (P.path.1 t (by omega)), fun eq => out (mem_vertices.mpr ⟨t, ht, eq.symm⟩)⟩
  have long (t : ℕ) (ht : t ≤ L.n) : L.p t ∈ J ∧ z ≠ L.p t := by
    rcases Nat.lt_trichotomy t j with lt | eq | gt
    · rw [left t lt]
      exact old (j-1-t) (by omega)
    · rw [eq, mid]
      exact ⟨root.apex, za⟩
    · rw [right t gt]
      exact old (P.n+j+1-t) (by omega)
  have short (t : ℕ) (ht : t ≤ 2) : q t ∈ J ∧ z ≠ q t := old (j-1+t) (by omega)
  refine wheel _ _ C {P.p j} L S apart (fun t ht => (long t ht).1)
    (fun t ht => (short t ht).1) (fun t ht => (long t ht).2)
    (fun t ht => (short t ht).2) (j-1-i) (j+1+(P.n-k)) 1 (by omega) (by omega)
    (by omega) (by omega) (show 1 < 2 by omega) ?_ ?_ ?_
  · rw [left (j-1-i) (by omega), show j-1-(j-1-i) = i by omega]
    exact zi
  · rw [right (j+1+(P.n-k)) (by omega), show P.n+j+1-(j+1+(P.n-k)) = k by omega]
    exact zk
  · change G.Adj z (q 1)
    rw [center]
    exact zj'

end CopyRoute

section CopyRim

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J : Finset V} {z : V} {n i j k : ℕ} {p : ℕ → V}

/-- Copy of `EHFAvoidance.no_three_rim` (OrderedGoal 17836) with the exclusion at `z` only. -/
theorem no_three_rim_at (wheel : SplitFree G J z) (zj : z ∈ J)
    (rim : Rim G (J.erase z) p n) (ij : i+2 ≤ j) (jk : j+2 ≤ k)
    (kn : k < n) (wrap : k+2 ≤ n+i)
    (zi : G.Adj z (p i)) (zj' : G.Adj z (p j)) (zk : G.Adj z (p k)) : False := by
  obtain ⟨q, rot, front, _⟩ := rim_rotate rim (i := i) (by omega)
  let W := pathPortion q 0 (n-1)
  have inside : W ⊆ J.erase z := by
    intro u hu
    obtain ⟨t, _, ht, rfl⟩ := mem_pathPortion.mp hu
    exact rot.inside t (by omega)
  have path : OnPath G W q (n-2+1) := by
    constructor
    · intro t ht
      exact mem_pathPortion.mpr ⟨t, Nat.zero_le _, by omega, rfl⟩
    · intro s t st ht
      obtain ⟨ne, edge⟩ := rot.pair s t st (by omega)
      exact ⟨ne, edge.trans (by omega)⟩
  let P : Route G W (q 0) (q (n-2)) := ⟨n-2, q, path, rfl, rfl⟩
  have tip (t : ℕ) (ht : t < n-1) :
      q t ≠ q (n-1) ∧ (G.Adj (q (n-1)) (q t) ↔ t = 0 ∨ t = n-2) := by
    obtain ⟨ne, edge⟩ := rot.pair t (n-1) ht (by omega)
    exact ⟨ne, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
  have last := Finset.mem_erase.mp (rot.inside (n-1) (by omega))
  have root : Rooted G J W (q 0) (q (n-2)) (q (n-1)) := by
    obtain ⟨ne, edge⟩ := path.2 0 (n-2) (by omega) (by omega)
    refine ⟨fun _ h => (Finset.mem_erase.mp (inside h)).2, last.2, ?_, ne, ?_,
      (tip 0 (by omega)).2.mpr (Or.inl rfl),
      (tip (n-2) (by omega)).2.mpr (Or.inr rfl), ?_⟩
    · intro h
      obtain ⟨t, _, ht, eq⟩ := mem_pathPortion.mp h
      exact (tip t ht).1 eq.symm
    · intro e
      have := edge.mp e
      omega
    · intro u hu e
      obtain ⟨t, _, ht, rfl⟩ := mem_pathPortion.mp hu
      rcases (tip t ht).2.mp e with eq | eq
      · exact Or.inl (congrArg q eq)
      · exact Or.inr (congrArg q eq)
  have out : z ∉ vertices P := fun hz =>
    (Finset.mem_erase.mp (inside (vertices_sub P hz))).1 rfl
  refine no_three_on_route_at wheel root P zj (Ne.symm last.1) out
    (i := 0) (j := j-i) (k := k-i) (by omega) (by omega)
    (show k-i ≤ n-2 by omega) ?_ ?_ ?_
  · change G.Adj z (q 0)
    rw [front 0 (by omega), Nat.add_zero]
    exact zi
  · change G.Adj z (q (j-i))
    rw [front (j-i) (by omega), show i+(j-i) = j by omega]
    exact zj'
  · change G.Adj z (q (k-i))
    rw [front (k-i) (by omega), show i+(k-i) = k by omega]
    exact zk

end CopyRim

section CopyFive

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J C D : Finset V} {a x y : V} {p : ℕ → V} {n i j k l : ℕ}

/-- Copy of `EHFAvoidance.five_marks` (OrderedGoal 17970) with the exclusion at `a` only. -/
theorem five_marks_at (wheel : SplitFree G J a) (aj : a ∈ J)
    (rim : Rim G (J.erase a) p n) (ip : 0 < i) (ij : i < j)
    (jk : j < k) (kl : k < l) (ln : l < n)
    (first : G.Adj a (p 0)) (ai : G.Adj a (p i)) (aj' : G.Adj a (p j))
    (ak : G.Adj a (p k)) (al : G.Adj a (p l)) :
    n = 5 ∧ ∀ t < 5, G.Adj a (p t) := by
  have one : i = 1 := by
    by_contra gap
    exact no_three_rim_at wheel aj rim (by omega) (by omega) (by omega) (by omega) first ai ak
  have two : j = 2 := by
    by_contra gap
    exact no_three_rim_at wheel aj rim (by omega) (by omega) ln (by omega) ai aj' al
  have three : k = 3 := by
    by_contra gap
    exact no_three_rim_at wheel aj rim (by omega) (by omega) (by omega) (by omega) first aj' ak
  have four : l = 4 := by
    by_contra gap
    exact no_three_rim_at wheel aj rim (by omega) (by omega) ln (by omega) ai ak al
  have five : n = 5 := by
    by_contra gap
    exact no_three_rim_at wheel aj rim (by omega) (by omega) ln (by omega) first aj' al
  refine ⟨five, ?_⟩
  intro t ht
  rcases (show t = 0 ∨ t = i ∨ t = j ∨ t = k ∨ t = l by omega) with
    h | h | h | h | h
  · exact h.symm ▸ first
  · exact h.symm ▸ ai
  · exact h.symm ▸ aj'
  · exact h.symm ▸ ak
  · exact h.symm ▸ al

end CopyFive

section Covered

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J : Finset V} {v z : V} {p : ℕ → V} {n : ℕ}

/-- Three pairwise nonadjacent neighbors of `z` on a hole, at increasing positions. -/
theorem stable_sorted (split : SplitFree G J z) (zj : z ∈ J) (rim : Rim G (J.erase z) p n)
    {i j l : ℕ} (ij : i < j) (jl : j < l) (ln : l < n)
    (nij : ¬ G.Adj (p i) (p j)) (njl : ¬ G.Adj (p j) (p l)) (nil : ¬ G.Adj (p i) (p l))
    (zi : G.Adj z (p i)) (zj' : G.Adj z (p j)) (zl : G.Adj z (p l)) : False := by
  have h1 := mt (rim.pair i j ij (by omega)).2.mpr nij
  have h2 := mt (rim.pair j l jl ln).2.mpr njl
  have h3 := mt (rim.pair i l (by omega) ln).2.mpr nil
  exact no_three_rim_at split zj rim (i := i) (j := j) (k := l) (by omega) (by omega) ln
    (by omega) zi zj' zl

/-- Three pairwise nonadjacent neighbors of `z` on a hole, in any order. -/
theorem stable_three (split : SplitFree G J z) (zj : z ∈ J) (rim : Rim G (J.erase z) p n)
    {i j l : ℕ} (hi : i < n) (hj : j < n) (hl : l < n)
    (dij : i ≠ j) (djl : j ≠ l) (dil : i ≠ l)
    (nij : ¬ G.Adj (p i) (p j)) (njl : ¬ G.Adj (p j) (p l)) (nil : ¬ G.Adj (p i) (p l))
    (zi : G.Adj z (p i)) (zj' : G.Adj z (p j)) (zl : G.Adj z (p l)) : False := by
  have nji : ¬ G.Adj (p j) (p i) := fun e => nij e.symm
  have nlj : ¬ G.Adj (p l) (p j) := fun e => njl e.symm
  have nli : ¬ G.Adj (p l) (p i) := fun e => nil e.symm
  rcases Nat.lt_or_gt_of_ne dij with ij | ji
  · rcases Nat.lt_or_gt_of_ne djl with jl | lj
    · exact stable_sorted split zj rim ij jl hl nij njl nil zi zj' zl
    · rcases Nat.lt_or_gt_of_ne dil with il | li
      · exact stable_sorted split zj rim il lj hj nil nlj nij zi zl zj'
      · exact stable_sorted split zj rim li ij hj nli nij nlj zl zi zj'
  · rcases Nat.lt_or_gt_of_ne djl with jl | lj
    · rcases Nat.lt_or_gt_of_ne dil with il | li
      · exact stable_sorted split zj rim ji il hl nji nil njl zj' zi zl
      · exact stable_sorted split zj rim jl li hi njl nli nji zj' zl zi
    · exact stable_sorted split zj rim lj ji hi nlj nji nli zl zj' zi

/-- The first form of "covered" (paper.tex 1224) gives the second (paper.tex 1225). -/
theorem covered_of_coveredIn (cov : CoveredIn G J v) : Covered G J v := by
  obtain ⟨vj, C, piece, cover⟩ := cov
  have eq : J ∩ exterior G v = C := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨wj, wext⟩ := Finset.mem_inter.mp hw
      have wv : w ≠ v := ((mem_exterior G).mp wext).1
      have mem : w ∈ C ∪ rim G J C := by
        rw [cover]
        exact Finset.mem_erase.mpr ⟨wv, wj⟩
      rcases Finset.mem_union.mp mem with h | h
      · exact h
      · obtain ⟨wnot, u, hu, edge⟩ := (mem_setNbhd G).mp (Finset.mem_inter.mp h).2
        exact False.elim (wnot (piece.2.2 u hu w hw edge))
    · exact piece.1
  refine ⟨vj, ?_, ?_, ?_⟩
  · rw [eq]
    exact piece.2.1.1
  · rw [eq]
    exact piece.2.1.2
  · intro w wj edge
    rw [eq]
    have wv : w ≠ v := edge.ne.symm
    have mem : w ∈ C ∪ rim G J C := by
      rw [cover]
      exact Finset.mem_erase.mpr ⟨wv, wj⟩
    rcases Finset.mem_union.mp mem with h | h
    · have out := (mem_exterior G).mp (Finset.mem_inter.mp (piece.1 h)).2
      exact False.elim (out.2 edge)
    · obtain ⟨_, u, hu, uw⟩ := (mem_setNbhd G).mp (Finset.mem_inter.mp h).2
      exact ⟨u, hu, uw.symm⟩

/-- Lemma 4.4 for the second form of "covered": a covered vertex of an induced subgraph of an
even-hole-free graph is not the center of a proper wheel of that subgraph. -/
theorem covered_no_properWheel (ehf : EvenHoleFree G) (covered : Covered G J v)
    (wheel : IsProperWheel G J p n v) : False := by
  obtain ⟨⟨rim, vj, off, three⟩, noPath, noEdge⟩ := wheel
  have rim' : Rim G (J.erase v) p n :=
    ⟨rim.long, fun i hi => Finset.mem_erase.mpr ⟨(off i hi).symm, rim.inside i hi⟩, rim.pair⟩
  have split : SplitFree G J v :=
    fun a b C D P Q far hp hq op oq l r i h1 h2 h3 h4 h5 e1 e2 e3 =>
      covered_wheel_excluded ehf J v covered a b C D P Q far hp hq op oq l r i
        h1 h2 h3 h4 h5 e1 e2 e3
  have card := card_rim rim v
  have odd := contacts_parity ehf rim off (by rw [← card]; exact three)
  by_cases k3 : (rimNeighbors G p n v).card = 3
  · obtain ⟨x, y, z, xy, xz, yz, eq⟩ := Finset.card_eq_three.mp k3
    have hx : x ∈ rimNeighbors G p n v := by
      rw [eq]; exact Finset.mem_insert_self _ _
    have hy : y ∈ rimNeighbors G p n v := by
      rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hz : z ∈ rimNeighbors G p n v := by
      rw [eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨i, hi, rfl, vi⟩ := mem_rim.mp hx
    obtain ⟨j, hj, rfl, vj'⟩ := mem_rim.mp hy
    obtain ⟨l, hl, rfl, vl⟩ := mem_rim.mp hz
    have dij : i ≠ j := fun e => xy (by rw [e])
    have dil : i ≠ l := fun e => xz (by rw [e])
    have djl : j ≠ l := fun e => yz (by rw [e])
    have e2 : ({p i, p j, p l} : Finset V) = {p j, p i, p l} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have e3 : ({p i, p j, p l} : Finset V) = {p i, p l, p j} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have e4 : ({p i, p j, p l} : Finset V) = {p j, p l, p i} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    by_cases A : G.Adj (p i) (p j)
    · by_cases B : G.Adj (p j) (p l)
      · by_cases C : G.Adj (p i) (p l)
        · have a1 := (rim.adj hi hj).mp A
          have a2 := (rim.adj hj hl).mp B
          have a3 := (rim.adj hi hl).mp C
          have := rim.long
          omega
        · exact noPath ⟨p i, p j, p l, xy, yz, xz, eq, A, B, C⟩
      · by_cases C : G.Adj (p i) (p l)
        · exact noPath ⟨p j, p i, p l, xy.symm, xz, yz, eq.trans e2, A.symm, C, B⟩
        · exact noEdge ⟨p i, p j, p l, xy, yz, xz, eq, A, B, C⟩
    · by_cases B : G.Adj (p j) (p l)
      · by_cases C : G.Adj (p i) (p l)
        · exact noPath ⟨p i, p l, p j, xz, yz.symm, xy, eq.trans e3, C, B.symm, A⟩
        · exact noEdge ⟨p j, p l, p i, yz, xz.symm, xy.symm, eq.trans e4, B,
            fun e => C e.symm, fun e => A e.symm⟩
      · by_cases C : G.Adj (p i) (p l)
        · exact noEdge ⟨p i, p l, p j, xz, yz.symm, xy, eq.trans e3, C,
            fun e => B e.symm, A⟩
        · exact stable_three split vj rim' hi hj hl dij djl dil A B C vi vj' vl
  · have five : 5 ≤ (contacts G p n v).card := by omega
    obtain ⟨f, mem, mono⟩ := exists_sorted (contacts G p n v) 5 five
    obtain ⟨n0, a0⟩ := mem_contacts.mp (mem 0 (by omega))
    obtain ⟨n1, a1⟩ := mem_contacts.mp (mem 1 (by omega))
    obtain ⟨n2, a2⟩ := mem_contacts.mp (mem 2 (by omega))
    obtain ⟨n3, a3⟩ := mem_contacts.mp (mem 3 (by omega))
    obtain ⟨n4, a4⟩ := mem_contacts.mp (mem 4 (by omega))
    have m01 := mono 0 1 (by omega) (by omega)
    have m12 := mono 1 2 (by omega) (by omega)
    have m23 := mono 2 3 (by omega) (by omega)
    have m34 := mono 3 4 (by omega) (by omega)
    obtain ⟨q, rot, front, _⟩ := rim_rotate rim' n0
    have at' (t : ℕ) (lo : f 0 ≤ t) (hi : t < n) (adj : G.Adj v (p t)) :
        G.Adj v (q (t - f 0)) := by
      rw [front (t - f 0) (by omega), show f 0 + (t - f 0) = t by omega]
      exact adj
    obtain ⟨len, all⟩ := five_marks_at split vj rot
      (i := f 1 - f 0) (j := f 2 - f 0) (k := f 3 - f 0) (l := f 4 - f 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := at' (f 0) le_rfl n0 a0; rwa [Nat.sub_self] at this)
      (at' (f 1) (by omega) n1 a1) (at' (f 2) (by omega) n2 a2)
      (at' (f 3) (by omega) n3 a3) (at' (f 4) (by omega) n4 a4)
    subst len
    exact no_five_of_covered ehf covered (Finset.Subset.refl J) q rot all

/-- A hub of an induced subgraph is a hub of every larger induced subgraph. -/
theorem hub_mono {W : Finset V} (sub : W ⊆ J) (hub : IsHub G W v) : IsHub G J v := by
  rcases hub with ⟨p, n, ⟨hole, cw, off, three⟩, noPath, noEdge⟩ | loaded
  · exact Or.inl ⟨p, n, ⟨hole_mono G sub hole, sub cw, off, three⟩, noPath, noEdge⟩
  · exact Or.inr (EHFHub.LoadedCorner.mono sub loaded)

end Covered

/-! ### Theta and near-prism -/

section Parity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J : Finset V}

/-- An induced path of length at least two as a `LinkPath` through its interior. -/
def routeLink {s t : V} (P : Route G J s t) (long : 2 ≤ P.n) :
    LinkPath G s t (pathPortion P.p 1 P.n) :=
  ⟨P.n, P.p, long, P.first, P.last,
    fun i pos lt => mem_pathPortion.mpr ⟨i, pos, lt, rfl⟩,
    fun i j lt le => P.path.2 i j lt (by omega)⟩

/-- No theta in an even-hole-free graph. -/
theorem no_theta (ehf : EvenHoleFree G) {s t : V} (theta : IsTheta G J s t) : False := by
  obtain ⟨P, long, apart⟩ := theta
  have far (i j : Fin 3) (ne : i ≠ j) :
      Far G (pathPortion (P i).p 1 (P i).n) (pathPortion (P j).p 1 (P j).n) := by
    intro c hc d hd
    obtain ⟨k, kpos, klt, rfl⟩ := mem_pathPortion.mp hc
    obtain ⟨l, lpos, llt, rfl⟩ := mem_pathPortion.mp hd
    exact apart i j ne k l kpos klt lpos llt
  have diff (i j : Fin 3) (ne : i ≠ j) : (P i).n % 2 ≠ (P j).n % 2 := fun parity =>
    incompatible_links G ehf (far i j ne) (routeLink (P i) (long i)) (routeLink (P j) (long j))
      parity
  have d01 := diff 0 1 (by decide)
  have d02 := diff 0 2 (by decide)
  have d12 := diff 1 2 (by decide)
  omega

/-- Two constituent paths of a near-prism whose lengths add up to at least two close a hole,
so the sum of their lengths is odd. -/
theorem prism_pair (ehf : EvenHoleFree G) {a b : Fin 3 → V}
    {P : (i : Fin 3) → Route G J (a i) (b i)} (paths : PrismPaths G J a b P)
    {i j : Fin 3} (ne : i ≠ j) (big : 2 ≤ (P i).n + (P j).n) :
    ((P i).n + (P j).n) % 2 = 1 := by
  let q (t : ℕ) := if t ≤ (P i).n then (P i).p t else (P j).p ((P i).n + (P j).n + 1 - t)
  have qa (t : ℕ) (ht : t ≤ (P i).n) : q t = (P i).p t := if_pos ht
  have qb (t : ℕ) (ht : (P i).n < t) : q t = (P j).p ((P i).n + (P j).n + 1 - t) :=
    if_neg (by omega)
  have rim : Rim G Finset.univ q ((P i).n + (P j).n + 2) := by
    refine ⟨by omega, fun _ _ => Finset.mem_univ _, ?_⟩
    intro s t st tL
    by_cases ht : t ≤ (P i).n
    · rw [qa s (by omega), qa t ht]
      obtain ⟨dist, edge⟩ := (P i).path.2 s t st (by omega)
      exact ⟨dist, edge.trans (by omega)⟩
    by_cases hs : (P i).n < s
    · rw [qb s hs, qb t (by omega)]
      obtain ⟨dist, edge⟩ := (P j).path.2 ((P i).n + (P j).n + 1 - t)
        ((P i).n + (P j).n + 1 - s) (by omega) (by omega)
      exact ⟨Ne.symm dist, (G.adj_comm _ _).trans (edge.trans (by omega))⟩
    · rw [qa s (by omega), qb t (by omega)]
      obtain ⟨dist, edge⟩ := paths i j ne s (by omega) ((P i).n + (P j).n + 1 - t) (by omega)
      exact ⟨dist, edge.trans (by omega)⟩
  have odd := rim_odd ehf rim
  omega

/-- No near-prism in an even-hole-free graph. -/
theorem no_nearPrism (ehf : EvenHoleFree G) {a b : Fin 3 → V} (prism : IsNearPrism G J a b) :
    False := by
  obtain ⟨P, paths, most⟩ := prism
  have p01 := prism_pair ehf paths (i := 0) (j := 1) (by decide)
  have p02 := prism_pair ehf paths (i := 0) (j := 2) (by decide)
  have p12 := prism_pair ehf paths (i := 1) (j := 2) (by decide)
  have m01 := most 0 1 (by decide)
  have m02 := most 0 2 (by decide)
  have m12 := most 1 2 (by decide)
  omega

end Parity

end Wheel

/-! ## The statements -/

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance Wheel

/-- The observation cited in the proof of Lemma 4.3 (paper.tex 1302). -/
theorem chudnovskySeymour_holds : Cited.chudnovskySeymour := by
  intro V _ _ G _ ehf
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, t, theta⟩
    exact no_theta ehf theta
  · rintro ⟨a, b, prism⟩
    exact no_nearPrism ehf prism
  · rintro ⟨p, n, c, wheel⟩
    exact no_evenWheel ehf wheel

/-- Lemma 4.3 (a). -/
theorem wheelParityA_holds : Statement.wheelParityA := by
  intro V _ _ G _ ehf
  obtain ⟨theta, prism, _⟩ := @chudnovskySeymour_holds V _ _ G _ ehf
  exact ⟨theta, prism⟩

/-- Lemma 4.3 (b). -/
theorem wheelParityB_holds : Statement.wheelParityB := by
  intro V _ _ G _ ehf p n x rim off pos even
  have card := card_rim rim x
  have two : (rimNeighbors G p n x).card = 2 := by
    by_contra h
    have three : 3 ≤ (contacts G p n x).card := by
      have := Nat.even_iff.mp even
      omega
    have odd := contacts_parity ehf rim off three
    have := Nat.even_iff.mp even
    omega
  obtain ⟨u, w, uw, eq⟩ := Finset.card_eq_two.mp two
  refine ⟨u, w, uw, eq, ?_⟩
  have hu : u ∈ rimNeighbors G p n x := by
    rw [eq]; exact Finset.mem_insert_self _ _
  have hw : w ∈ rimNeighbors G p n x := by
    rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨i, hi, rfl, xi⟩ := mem_rim.mp hu
  obtain ⟨j, hj, rfl, xj⟩ := mem_rim.mp hw
  have only (t : ℕ) (ht : t < n) (adj : G.Adj x (p t)) : t = i ∨ t = j := by
    have mem : p t ∈ rimNeighbors G p n x := mem_rim.mpr ⟨t, ht, rfl, adj⟩
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with e | e
    · left
      by_contra ne
      exact rim.distinct ht hi ne e
    · right
      by_contra ne
      exact rim.distinct ht hj ne e
  have dij : i ≠ j := fun e => uw (by rw [e])
  rcases Nat.lt_or_gt_of_ne dij with lt | gt
  · exact two_contacts ehf rim off lt hj xi xj only
  · exact (two_contacts ehf rim off gt hi xj xi (fun t ht adj => (only t ht adj).symm)).symm

/-- Lemma 4.4 (lem:wheel). -/
theorem wheel_holds : Statement.wheel := by
  intro V _ _ G _ ehf J v cov
  rintro ⟨p, n, wheel⟩
  exact covered_no_properWheel ehf (covered_of_coveredIn cov) wheel

/-- The proper wheel theorem for even-hole-free graphs (paper.tex 1315-1317), derived from
Lemma 4.4 in the subgraph induced by `{v} ∪ D ∪ (N(v) ∩ N(D))`. -/
theorem properWheel_holds : Cited.properWheel := by
  intro V _ _ G _ ehf p n v wheel D piece all
  obtain ⟨⟨rim, _, off, three⟩, noPath, noEdge⟩ := wheel
  let J : Finset V := insert v (D ∪ (nbhd G v ∩ setNbhd G D))
  have dext : D ⊆ exterior G v := piece.1
  have eq : J ∩ exterior G v = D := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨wj, wext⟩ := Finset.mem_inter.mp hw
      obtain ⟨wv, wn⟩ := (mem_exterior G).mp wext
      rcases Finset.mem_insert.mp wj with e | h
      · exact False.elim (wv e)
      · rcases Finset.mem_union.mp h with h | h
        · exact h
        · exact False.elim (wn ((mem_nbhd G).mp (Finset.mem_inter.mp h).1))
    · intro w hw
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hw), dext hw⟩
  have covered : Covered G J v := by
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · rw [eq]
      exact piece.2.1.1
    · rw [eq]
      exact piece.2.1.2
    · intro w wj edge
      rw [eq]
      rcases Finset.mem_insert.mp wj with e | h
      · exact False.elim (edge.ne.symm e)
      · rcases Finset.mem_union.mp h with h | h
        · exact False.elim (((mem_exterior G).mp (dext h)).2 edge)
        · obtain ⟨_, u, hu, uw⟩ := (mem_setNbhd G).mp (Finset.mem_inter.mp h).2
          exact ⟨u, hu, uw.symm⟩
  have inside (i : ℕ) (hi : i < n) : p i ∈ J := by
    have mem := all i hi
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp mem with h | h
    · exact Finset.mem_union_left _ h
    · by_cases edge : G.Adj v (p i)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(mem_nbhd G).mpr edge, h⟩)
      · obtain ⟨_, u, hu, uw⟩ := (mem_setNbhd G).mp h
        have out : p i ∈ exterior G v := (mem_exterior G).mpr ⟨(off i hi).symm, edge⟩
        exact Finset.mem_union_left _ (piece.2.2 u hu (p i) out uw)
  exact covered_no_properWheel ehf covered
    ⟨⟨⟨rim.long, inside, rim.pair⟩, Finset.mem_insert_self _ _, off, three⟩, noPath, noEdge⟩

/-- Lemma 4.5 (lem:nohub), first sentence. -/
theorem noHub_holds : Statement.noHub := by
  intro V _ _ G _ ehf J v cov hub
  have covered := covered_of_coveredIn cov
  rcases hub with ⟨p, n, wheel⟩ | loaded
  · exact covered_no_properWheel ehf covered wheel
  · exact EHFHub.covered_not_loadedCorner ehf covered loaded

/-- Lemma 4.5 (lem:nohub), second sentence. -/
theorem noHubSubset_holds : Statement.noHubSubset := by
  intro V _ _ G _ ehf J U sub cov v hv hub
  exact @noHub_holds V _ _ G _ ehf J v (cov v hv) (hub_mono sub hub)

end EHFPaper
