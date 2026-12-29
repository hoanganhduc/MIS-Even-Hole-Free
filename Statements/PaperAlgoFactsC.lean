import Statements.PaperAlgoFacts

/-!
# Explanatory assertions of Sections 1 and 7 (paper.tex 307, 441, 3653)

`Statement.shortestCycleEvenHole`, `Statement.pathWithCenterHole` and
`Statement.weightedExchangeShortfall` with their proofs. Helpers are in `EHFPaper.AlgoFactsC`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace EHFPaper

noncomputable section

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Statement

/-- paper.tex 307: for independent sets `I₁`, `I₂` of any graph (no even-hole-free hypothesis),
`G[I₁ ∪ I₂]` is bipartite, and every cycle `c` of `G[I₁ ∪ I₂]` (a Mathlib cycle of the induced
graph) whose length is minimum among all its cycles is an even hole of `G`: the vertices of `c`
in order form a `Rim` (adjacency of `G`, induced, length at least four) inside `I₁ ∪ I₂` of even
length. Also: `G[I₁ ∪ I₂]` has a cycle iff `G` has an even hole inside `I₁ ∪ I₂`, and it is a
forest when `G` is even-hole-free. -/
def shortestCycleEvenHole : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₁ I₂ : Finset V), Independent G I₁ → Independent G I₂ →
      (G.induce (↑(I₁ ∪ I₂) : Set V)).IsBipartite ∧
      (∀ v (c : (G.induce (↑(I₁ ∪ I₂) : Set V)).Walk v v), c.IsCycle →
        (∀ u (d : (G.induce (↑(I₁ ∪ I₂) : Set V)).Walk u u), d.IsCycle →
          c.length ≤ d.length) →
        Rim G (I₁ ∪ I₂) (fun i => (c.getVert i).1) c.length ∧ Even c.length) ∧
      (¬ (G.induce (↑(I₁ ∪ I₂) : Set V)).IsAcyclic ↔
        ∃ (p : ℕ → V) (n : ℕ), Rim G (I₁ ∪ I₂) p n ∧ Even n) ∧
      (EvenHoleFree G → (G.induce (↑(I₁ ∪ I₂) : Set V)).IsAcyclic)

/-- paper.tex 441: for nonadjacent neighbors `a ≠ b` of `x` and an induced `a`-`b` path `P` of any
`G[W]` whose interior lies outside `N[x]` (no even-hole-free hypothesis), the cyclic sequence
`P.p 0, …, P.p P.n, x` is a hole of `G` of length `P.n + 2` with vertex set `V(P) ∪ {x}`, so
`V(P) ∪ {x}` induces this hole. The paper's case is `W = V(G)`. -/
def pathWithCenterHole : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (x a b : V), G.Adj x a → G.Adj x b → a ≠ b → ¬ G.Adj a b →
      ∀ P : Route G W a b, (∀ i, 0 < i → i < P.n → P.p i ∈ exterior G x) →
        Rim G (insert x (vertices P)) (fun i => if i ≤ P.n then P.p i else x) (P.n + 2) ∧
          pathPortion (fun i => if i ≤ P.n then P.p i else x) 0 (P.n + 2) =
            insert x (vertices P)

/-- paper.tex 3652-3653, read as an existence claim: there are an even-hole-free graph, positive
weights `w`, adjacent `x`, `r` with weighted `α(U(x,r) \ N(r)) < α(U(x,r))`, and an independent
`T ⊆ N(x)` with `r ∈ T`, such that `h_w(S)`, the largest weight of an independent subset of
`R \ N(S)` with `R = V \ N[x]` (weighted `EHFExchange.completion`), increases strictly from
`S = T` to `S = T \ {r}` but by less than `w(r)`, so `w(T \ {r}) + h_w(T \ {r}) < w(T) + h_w(T)`. -/
def weightedExchangeShortfall : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj) (w : V → ℕ) (x r : V) (T : Finset V),
    EvenHoleFree G ∧ G.Adj x r ∧ (∀ u, 0 < w u) ∧ T ⊆ nbhd G x ∧ Independent G T ∧ r ∈ T ∧
      weightedAlpha G w (touched G x r \ nbhd G r) < weightedAlpha G w (touched G x r) ∧
      weightedAlpha G w (exterior G x \ setNbhd G T) <
        weightedAlpha G w (exterior G x \ setNbhd G (T.erase r)) ∧
      weightedAlpha G w (exterior G x \ setNbhd G (T.erase r)) <
        weightedAlpha G w (exterior G x \ setNbhd G T) + w r ∧
      weight w (T.erase r) + weightedAlpha G w (exterior G x \ setNbhd G (T.erase r)) <
        weight w T + weightedAlpha G w (exterior G x \ setNbhd G T)

end Statement

namespace AlgoFactsC

/-! ### Walks along index functions -/

/-- The walk `f 0, f 1, …, f m` of `H` along consecutive adjacent values of `f`. -/
def seqWalk {W : Type*} (H : SimpleGraph W) : (m : ℕ) → (f : ℕ → W) →
    (∀ k < m, H.Adj (f k) (f (k + 1))) → H.Walk (f 0) (f m)
  | 0, _, _ => SimpleGraph.Walk.nil
  | m + 1, f, h => SimpleGraph.Walk.cons (h 0 (by omega))
      (seqWalk H m (fun k => f (k + 1)) (fun k hk => h (k + 1) (by omega)))

theorem seqWalk_length {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    ∀ (f : ℕ → W) (h : ∀ k < m, H.Adj (f k) (f (k + 1))), (seqWalk H m f h).length = m := by
  induction m with
  | zero =>
    intro f h
    rfl
  | succ m ih =>
    intro f h
    simp only [seqWalk, SimpleGraph.Walk.length_cons, ih]

theorem seqWalk_getVert {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    ∀ (f : ℕ → W) (h : ∀ k < m, H.Adj (f k) (f (k + 1))) (i : ℕ), i ≤ m →
      (seqWalk H m f h).getVert i = f i := by
  induction m with
  | zero =>
    intro f h i hi
    obtain rfl : i = 0 := by omega
    exact SimpleGraph.Walk.getVert_zero _
  | succ m ih =>
    intro f h i hi
    cases i with
    | zero => exact SimpleGraph.Walk.getVert_zero _
    | succ i =>
      have e := ih (fun k => f (k + 1)) (fun k hk => h (k + 1) (by omega)) i (by omega)
      simp only [seqWalk, SimpleGraph.Walk.getVert_cons_succ]
      exact e

theorem seqWalk_isPath {W : Type*} (H : SimpleGraph W) (m : ℕ) (f : ℕ → W)
    (h : ∀ k < m, H.Adj (f k) (f (k + 1)))
    (inj : ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j) : (seqWalk H m f h).IsPath := by
  apply (SimpleGraph.Walk.IsPath.getVert_injOn_iff _).mp
  intro i hi j hj e
  have len := seqWalk_length H m f h
  have hi' : i ≤ m := by
    have h1 : i ≤ (seqWalk H m f h).length := hi
    omega
  have hj' : j ≤ m := by
    have h1 : j ≤ (seqWalk H m f h).length := hj
    omega
  rw [seqWalk_getVert H m f h i hi', seqWalk_getVert H m f h j hj'] at e
  exact inj i j hi' hj' e

/-- Closing the walk `f 0, …, f m` (`m ≥ 2`, distinct values) by the edge `f m f 0` gives a cycle
of length `m + 1`. -/
theorem seqWalk_cycle {W : Type*} (H : SimpleGraph W) (m : ℕ) (f : ℕ → W)
    (h : ∀ k < m, H.Adj (f k) (f (k + 1)))
    (inj : ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j) (two : 2 ≤ m)
    (close : H.Adj (f m) (f 0)) :
    (SimpleGraph.Walk.cons close (seqWalk H m f h)).IsCycle ∧
      (SimpleGraph.Walk.cons close (seqWalk H m f h)).length = m + 1 := by
  have path := seqWalk_isPath H m f h inj
  have len := seqWalk_length H m f h
  have total : (SimpleGraph.Walk.cons close (seqWalk H m f h)).length = m + 1 := by
    rw [SimpleGraph.Walk.length_cons, len]
  refine ⟨?_, total⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨path, fun hmem => ?_⟩
  rw [Sym2.eq_swap] at hmem
  have one := path.length_eq_one_of_mem_edges hmem
  omega

/-! ### Shortest cycles in the union of two independent sets -/

section Cycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The two ends of an edge of `G[I₁ ∪ I₂]` lie on different sides of `I₁`. -/
theorem union_alt {I₁ I₂ : Finset V} (h₁ : Independent G I₁) (h₂ : Independent G I₂)
    {u w : V} (hu : u ∈ I₁ ∪ I₂) (hw : w ∈ I₁ ∪ I₂) (adj : G.Adj u w) :
    (u ∈ I₁ ↔ w ∉ I₁) := by
  constructor
  · intro uI wI
    exact h₁ u uI w wI adj
  · intro wI
    by_contra uI
    exact h₂ u ((Finset.mem_union.mp hu).resolve_left uI) w
      ((Finset.mem_union.mp hw).resolve_left wI) adj

/-- `G[I₁ ∪ I₂]` is bipartite, with sides `I₁` and `I₂ \ I₁`. -/
theorem union_bipartite {I₁ I₂ : Finset V} (h₁ : Independent G I₁) (h₂ : Independent G I₂) :
    (G.induce (↑(I₁ ∪ I₂) : Set V)).IsBipartite := by
  refine SimpleGraph.IsBipartiteWith.isBipartite (G := G.induce (↑(I₁ ∪ I₂) : Set V))
    (s := {v | v.1 ∈ I₁}) (t := {v | v.1 ∉ I₁}) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hs ht
    exact ht hs
  · intro v w adj
    have alt := union_alt h₁ h₂ (Finset.mem_coe.mp v.2) (Finset.mem_coe.mp w.2) adj
    by_cases hv : v.1 ∈ I₁
    · exact Or.inl ⟨hv, alt.mp hv⟩
    · exact Or.inr ⟨hv, Classical.byContradiction fun hw => hv (alt.mpr hw)⟩

/-- If membership in `I` alternates along `p 0, …, p n` and `p n = p 0`, then `n` is even. -/
theorem even_of_closed {I : Finset V} (p : ℕ → V) (n : ℕ)
    (alt : ∀ k < n, (p k ∈ I ↔ p (k + 1) ∉ I)) (closed : p n = p 0) : Even n := by
  have key : ∀ k, k ≤ n → ((p k ∈ I ↔ p 0 ∈ I) ↔ Even k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => Iff.rfl⟩
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := alt k (by omega)
      rw [Nat.even_add_one]
      tauto
  have this := key n le_rfl
  rw [closed] at this
  exact this.mp Iff.rfl

/-- A cycle of `G[S]` of minimum length among all cycles of `G[S]` has no chord. -/
theorem shortest_pair {S : Finset V} {v} {c : (G.induce (↑S : Set V)).Walk v v}
    (hc : c.IsCycle)
    (hmin : ∀ u (d : (G.induce (↑S : Set V)).Walk u u), d.IsCycle → c.length ≤ d.length) :
    ∀ i j, i < j → j < c.length → (c.getVert i).1 ≠ (c.getVert j).1 ∧
      (G.Adj (c.getVert i).1 (c.getVert j).1 ↔ i + 1 = j ∨ i = 0 ∧ j + 1 = c.length) := by
  have three := hc.three_le_length
  have inj : ∀ a b, a ≤ c.length - 1 → b ≤ c.length - 1 → c.getVert a = c.getVert b →
      a = b := by
    intro a b ha hb e
    have ha' : a ∈ ({k | k ≤ c.length - 1} : Set ℕ) := ha
    have hb' : b ∈ ({k | k ≤ c.length - 1} : Set ℕ) := hb
    exact hc.getVert_injOn' ha' hb' e
  have closed : c.getVert c.length = c.getVert 0 := by
    rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  intro i j ij jn
  refine ⟨fun e => absurd (inj i j (by omega) (by omega) (Subtype.ext e)) (by omega), ?_⟩
  constructor
  · intro adj
    by_contra hno
    have adjF : ∀ k < j - i, (G.induce (↑S : Set V)).Adj (c.getVert (i + k))
        (c.getVert (i + (k + 1))) := by
      intro k hk
      exact c.adj_getVert_succ (show i + k < c.length by omega)
    have injF : ∀ a b, a ≤ j - i → b ≤ j - i → c.getVert (i + a) = c.getVert (i + b) →
        a = b := by
      intro a b ha hb e
      have := inj (i + a) (i + b) (by omega) (by omega) e
      omega
    have closeF : (G.induce (↑S : Set V)).Adj (c.getVert (i + (j - i)))
        (c.getVert (i + 0)) := by
      rw [show i + (j - i) = j by omega, Nat.add_zero]
      exact adj.symm
    obtain ⟨cyc, len⟩ := seqWalk_cycle (G.induce (↑S : Set V)) (j - i)
      (fun k => c.getVert (i + k)) adjF injF (by omega) closeF
    have := hmin _ _ cyc
    omega
  · rintro (e | ⟨e0, e1⟩)
    · subst e
      exact c.adj_getVert_succ (show i < c.length by omega)
    · subst e0
      have a := c.adj_getVert_succ (show j < c.length by omega)
      rw [e1, closed] at a
      exact a.symm

/-- A cycle of `G[I₁ ∪ I₂]` of minimum length is an even hole of `G` inside `I₁ ∪ I₂`. -/
theorem shortest_rim {I₁ I₂ : Finset V} (h₁ : Independent G I₁) (h₂ : Independent G I₂)
    {v} {c : (G.induce (↑(I₁ ∪ I₂) : Set V)).Walk v v} (hc : c.IsCycle)
    (hmin : ∀ u (d : (G.induce (↑(I₁ ∪ I₂) : Set V)).Walk u u), d.IsCycle →
      c.length ≤ d.length) :
    Rim G (I₁ ∪ I₂) (fun i => (c.getVert i).1) c.length ∧ Even c.length := by
  have three := hc.three_le_length
  have alt : ∀ k < c.length, ((c.getVert k).1 ∈ I₁ ↔ (c.getVert (k + 1)).1 ∉ I₁) :=
    fun k hk => union_alt h₁ h₂ (Finset.mem_coe.mp (c.getVert k).2)
      (Finset.mem_coe.mp (c.getVert (k + 1)).2) (c.adj_getVert_succ hk)
  have closed : (c.getVert c.length).1 = (c.getVert 0).1 := by
    rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  have ev : Even c.length :=
    even_of_closed (I := I₁) (fun i => (c.getVert i).1) c.length alt closed
  have four : 4 ≤ c.length := by
    obtain ⟨r, hr⟩ := ev
    omega
  exact ⟨⟨four, fun i _ => Finset.mem_coe.mp (c.getVert i).2, shortest_pair hc hmin⟩, ev⟩

/-- A hole of `G` inside `S` gives a cycle of `G[S]`. -/
theorem hole_cycle {S : Finset V} {p : ℕ → V} {n : ℕ} (rim : Rim G S p n) :
    ¬ (G.induce (↑S : Set V)).IsAcyclic := by
  have long := rim.long
  have pos : 0 < n := by omega
  obtain ⟨f, fval⟩ : ∃ f : ℕ → (↑S : Set V), ∀ k < n, (f k).1 = p k :=
    ⟨fun k => ⟨p (k % n), Finset.mem_coe.mpr (rim.inside (k % n) (Nat.mod_lt k pos))⟩,
      fun k hk => by
        show p (k % n) = p k
        rw [Nat.mod_eq_of_lt hk]⟩
  have adjF : ∀ k < n - 1, (G.induce (↑S : Set V)).Adj (f k) (f (k + 1)) := by
    intro k hk
    show G.Adj (f k).1 (f (k + 1)).1
    rw [fval k (by omega), fval (k + 1) (by omega)]
    exact (rim.pair k (k + 1) (by omega) (by omega)).2.mpr (Or.inl rfl)
  have injF : ∀ a b, a ≤ n - 1 → b ≤ n - 1 → f a = f b → a = b := by
    intro a b ha hb e
    have e' : p a = p b :=
      (fval a (by omega)).symm.trans ((congrArg Subtype.val e).trans (fval b (by omega)))
    by_contra ne
    exact rim.distinct (i := a) (j := b) (by omega) (by omega) ne e'
  have closeF : (G.induce (↑S : Set V)).Adj (f (n - 1)) (f 0) := by
    show G.Adj (f (n - 1)).1 (f 0).1
    rw [fval (n - 1) (by omega), fval 0 pos]
    exact ((rim.pair 0 (n - 1) (by omega) (by omega)).2.mpr (Or.inr ⟨rfl, by omega⟩)).symm
  obtain ⟨cyc, _⟩ :=
    seqWalk_cycle (G.induce (↑S : Set V)) (n - 1) f adjF injF (by omega) closeF
  intro acyc
  exact acyc _ cyc

/-- If `G[I₁ ∪ I₂]` has a cycle, then `G` has an even hole inside `I₁ ∪ I₂`. -/
theorem cycle_hole {I₁ I₂ : Finset V} (h₁ : Independent G I₁) (h₂ : Independent G I₂)
    (cyc : ¬ (G.induce (↑(I₁ ∪ I₂) : Set V)).IsAcyclic) :
    ∃ (p : ℕ → V) (n : ℕ), Rim G (I₁ ∪ I₂) p n ∧ Even n := by
  classical
  have ex : ∃ m, ∃ v, ∃ c : (G.induce (↑(I₁ ∪ I₂) : Set V)).Walk v v,
      c.IsCycle ∧ c.length = m := by
    by_contra hno
    apply cyc
    intro v c hc
    exact hno ⟨c.length, v, c, hc, rfl⟩
  obtain ⟨v, c, hc, hlen⟩ := Nat.find_spec ex
  refine ⟨_, _, shortest_rim h₁ h₂ hc ?_⟩
  intro u d hd
  rw [hlen]
  exact Nat.find_min' ex ⟨u, d, hd, rfl⟩

end Cycles

/-! ### An induced path closed through a common neighbor of its ends -/

section Center

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The path `P` followed by `x` is a hole of `G` with vertex set `V(P) ∪ {x}`. -/
theorem center_rim {W : Finset V} {x a b : V} (xa : G.Adj x a) (xb : G.Adj x b) (ne : a ≠ b)
    (nonadj : ¬ G.Adj a b) (P : Route G W a b)
    (interior : ∀ i, 0 < i → i < P.n → P.p i ∈ exterior G x)
    (h : ℕ → V) (hp : ∀ i ≤ P.n, h i = P.p i) (hx : h (P.n + 1) = x) :
    Rim G (insert x (vertices P)) h (P.n + 2) ∧
      pathPortion h 0 (P.n + 2) = insert x (vertices P) := by
  have pair := P.path.2
  have first := P.first
  have last := P.last
  have n0 : P.n ≠ 0 := by
    intro e
    rw [e] at last
    exact ne (first.symm.trans last)
  have n1 : P.n ≠ 1 := by
    intro e
    have edge := (pair 0 1 (by omega) (by omega)).2.mpr rfl
    rw [e] at last
    rw [first, last] at edge
    exact nonadj edge
  have off : ∀ i ≤ P.n, P.p i ≠ x := by
    intro i hi
    by_cases i0 : i = 0
    · rw [i0, first]
      exact (G.ne_of_adj xa).symm
    · by_cases iP : i = P.n
      · rw [iP, last]
        exact (G.ne_of_adj xb).symm
      · exact ((mem_exterior G).mp (interior i (by omega) (by omega))).1
  have sees : ∀ i ≤ P.n, (G.Adj (P.p i) x ↔ i = 0 ∨ i = P.n) := by
    intro i hi
    constructor
    · intro adj
      by_contra hno
      exact ((mem_exterior G).mp (interior i (by omega) (by omega))).2 adj.symm
    · rintro (e | e)
      · rw [e, first]
        exact xa.symm
      · rw [e, last]
        exact xb.symm
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases iP : i ≤ P.n
    · rw [hp i iP]
      exact Finset.mem_insert_of_mem (at_vertex P iP)
    · rw [show i = P.n + 1 by omega, hx]
      exact Finset.mem_insert_self x _
  · intro i j ij jn
    by_cases jP : j ≤ P.n
    · rw [hp i (by omega), hp j jP]
      obtain ⟨d, e⟩ := pair i j ij (by omega)
      refine ⟨d, e.trans ?_⟩
      constructor
      · intro hh
        omega
      · intro hh
        omega
    · obtain rfl : j = P.n + 1 := by omega
      rw [hp i (by omega), hx]
      refine ⟨off i (by omega), (sees i (by omega)).trans ?_⟩
      constructor
      · intro hh
        omega
      · intro hh
        omega
  · ext v
    rw [mem_pathPortion, Finset.mem_insert, mem_vertices]
    constructor
    · rintro ⟨j, _, jn, rfl⟩
      by_cases jP : j ≤ P.n
      · exact Or.inr ⟨j, jP, (hp j jP).symm⟩
      · left
        rw [show j = P.n + 1 by omega, hx]
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨P.n + 1, by omega, by omega, hx.symm⟩
      · exact ⟨i, by omega, by omega, (hp i hi).symm⟩

end Center

end AlgoFactsC

/-- paper.tex 307. -/
theorem shortestCycleEvenHole_holds : Statement.shortestCycleEvenHole := by
  intro V _ _ G _ I₁ I₂ h₁ h₂
  have iff : ¬ (G.induce (↑(I₁ ∪ I₂) : Set V)).IsAcyclic ↔
      ∃ (p : ℕ → V) (n : ℕ), Rim G (I₁ ∪ I₂) p n ∧ Even n :=
    ⟨AlgoFactsC.cycle_hole h₁ h₂, fun ⟨p, n, rim, _⟩ => AlgoFactsC.hole_cycle rim⟩
  refine ⟨AlgoFactsC.union_bipartite h₁ h₂,
    fun v c hc hmin => AlgoFactsC.shortest_rim h₁ h₂ hc hmin, iff, fun ehf => ?_⟩
  by_contra cyc
  obtain ⟨p, n, rim, ev⟩ := iff.mp cyc
  exact (evenHoleFree_iff G).mp ehf p n ⟨rim.long, fun i _ => Finset.mem_univ _, rim.pair⟩ ev

/-- paper.tex 441. -/
theorem pathWithCenterHole_holds : Statement.pathWithCenterHole := by
  intro V _ _ G _ W x a b xa xb ne nonadj P interior
  refine AlgoFactsC.center_rim xa xb ne nonadj P interior
    (fun i => if i ≤ P.n then P.p i else x) (fun i hi => ?_) ?_
  · exact if_pos hi
  · exact if_neg (show ¬ (P.n + 1 ≤ P.n) by omega)

open AlgoFacts in
/-- paper.tex 3652-3653, with the path `0 1 2` and weights `1, 10, 1`, `x = 0`, `r = 1`,
`T = {1}`. -/
theorem weightedExchangeShortfall_holds : Statement.weightedExchangeShortfall := by
  have ext2 : ∀ u : Fin 3, u ≠ 0 ∧ ¬ pathGraph.Adj 0 u → u = 2 := by decide
  have e01 : pathGraph.Adj 0 1 := by decide
  have e12 : pathGraph.Adj 1 2 := by decide
  have mem2 : (2 : Fin 3) ∈ touched pathGraph 0 1 :=
    (mem_touched pathGraph).mpr (Hit.start (by decide) (by decide) e12)
  have w2 : weight pathWeight ({2} : Finset (Fin 3)) = 1 := by
    rw [weight, Finset.sum_singleton]
    rfl
  have w1 : weight pathWeight ({1} : Finset (Fin 3)) = 10 := by
    rw [weight, Finset.sum_singleton]
    rfl
  have w0 : weight pathWeight (∅ : Finset (Fin 3)) = 0 := by
    simp [weight]
  have p1 : pathWeight 1 = 10 := rfl
  have erase1 : ({1} : Finset (Fin 3)).erase 1 = ∅ := Finset.erase_singleton 1
  have ehf : EvenHoleFree pathGraph := by
    intro n hn _ ⟨f, inj, _⟩
    have := Fintype.card_le_of_injective f inj
    simp at this
    omega
  have pos : ∀ u, 0 < pathWeight u := by
    intro u
    unfold pathWeight
    split <;> omega
  have sub : ({1} : Finset (Fin 3)) ⊆ nbhd pathGraph 0 :=
    Finset.singleton_subset_iff.mpr ((mem_nbhd pathGraph).mpr e01)
  have hyp : weightedAlpha pathGraph pathWeight (touched pathGraph 0 1 \ nbhd pathGraph 1) <
      weightedAlpha pathGraph pathWeight (touched pathGraph 0 1) := by
    have lhs : weightedAlpha pathGraph pathWeight
        (touched pathGraph 0 1 \ nbhd pathGraph 1) ≤ 0 := by
      unfold weightedAlpha
      apply Finset.sup_le
      intro I hI
      obtain ⟨sub, _⟩ := (mem_independentFamily pathGraph _ I).mp hI
      have empty : I = ∅ := by
        by_contra ne
        obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr ne
        obtain ⟨ut, un⟩ := Finset.mem_sdiff.mp (sub hu)
        have u2 : u = 2 :=
          ext2 u ((mem_exterior pathGraph).mp ((touched_domain pathGraph 0 1).inside ut))
        rw [u2] at un
        exact un ((mem_nbhd pathGraph).mpr e12)
      rw [empty]
      simp [weight]
    have rhs : weight pathWeight ({2} : Finset (Fin 3)) ≤
        weightedAlpha pathGraph pathWeight (touched pathGraph 0 1) :=
      Finset.le_sup (f := weight pathWeight)
        ((mem_independentFamily pathGraph _ _).mpr
          ⟨Finset.singleton_subset_iff.mpr mem2, indep_single 2⟩)
    have pos2 : 0 < weight pathWeight ({2} : Finset (Fin 3)) := by rw [w2]; exact Nat.one_pos
    exact (lhs.trans_lt pos2).trans_le rhs
  have hT : weightedAlpha pathGraph pathWeight
      (exterior pathGraph 0 \ setNbhd pathGraph {1}) ≤ 0 := by
    unfold weightedAlpha
    apply Finset.sup_le
    intro I hI
    obtain ⟨sub, _⟩ := (mem_independentFamily pathGraph _ I).mp hI
    have empty : I = ∅ := by
      by_contra ne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      obtain ⟨ue, un⟩ := Finset.mem_sdiff.mp (sub hu)
      have u2 : u = 2 := ext2 u ((mem_exterior pathGraph).mp ue)
      rw [u2] at un
      exact un ((mem_setNbhd pathGraph).mpr ⟨by decide, 1, Finset.mem_singleton_self 1, e12⟩)
    rw [empty]
    simp [weight]
  have mem2' : (2 : Fin 3) ∈ exterior pathGraph 0 \ setNbhd pathGraph ∅ := by
    refine Finset.mem_sdiff.mpr ⟨(mem_exterior pathGraph).mpr ⟨by decide, by decide⟩, ?_⟩
    intro hs
    obtain ⟨_, z, hz, _⟩ := (mem_setNbhd pathGraph).mp hs
    exact Finset.notMem_empty z hz
  have hSlow : 1 ≤ weightedAlpha pathGraph pathWeight
      (exterior pathGraph 0 \ setNbhd pathGraph ∅) := by
    have le := Finset.le_sup (f := weight pathWeight)
      ((mem_independentFamily pathGraph _ _).mpr
        ⟨Finset.singleton_subset_iff.mpr mem2', indep_single 2⟩)
    rw [w2] at le
    exact le
  have hSup : weightedAlpha pathGraph pathWeight
      (exterior pathGraph 0 \ setNbhd pathGraph ∅) ≤ 1 := by
    unfold weightedAlpha
    apply Finset.sup_le
    intro I hI
    obtain ⟨sub, _⟩ := (mem_independentFamily pathGraph _ I).mp hI
    have inc : I ⊆ ({2} : Finset (Fin 3)) := by
      intro u hu
      rw [ext2 u ((mem_exterior pathGraph).mp (Finset.mem_sdiff.mp (sub hu)).1)]
      exact Finset.mem_singleton_self 2
    have le := Finset.sum_le_sum_of_subset (f := pathWeight) inc
    calc weight pathWeight I ≤ weight pathWeight ({2} : Finset (Fin 3)) := le
      _ = 1 := w2
  have hT0 : weightedAlpha pathGraph pathWeight
      (exterior pathGraph 0 \ setNbhd pathGraph {1}) = 0 := by omega
  have hS1 : weightedAlpha pathGraph pathWeight
      (exterior pathGraph 0 \ setNbhd pathGraph (({1} : Finset (Fin 3)).erase 1)) = 1 := by
    rw [erase1]
    exact le_antisymm hSup hSlow
  have gain : weightedAlpha pathGraph pathWeight (exterior pathGraph 0 \ setNbhd pathGraph {1}) <
      weightedAlpha pathGraph pathWeight
        (exterior pathGraph 0 \ setNbhd pathGraph (({1} : Finset (Fin 3)).erase 1)) := by
    rw [hT0, hS1]
    omega
  have small : weightedAlpha pathGraph pathWeight
        (exterior pathGraph 0 \ setNbhd pathGraph (({1} : Finset (Fin 3)).erase 1)) <
      weightedAlpha pathGraph pathWeight (exterior pathGraph 0 \ setNbhd pathGraph {1}) +
        pathWeight 1 := by
    rw [hT0, hS1, p1]
    omega
  have total : weight pathWeight (({1} : Finset (Fin 3)).erase 1) +
        weightedAlpha pathGraph pathWeight
          (exterior pathGraph 0 \ setNbhd pathGraph (({1} : Finset (Fin 3)).erase 1)) <
      weight pathWeight ({1} : Finset (Fin 3)) +
        weightedAlpha pathGraph pathWeight (exterior pathGraph 0 \ setNbhd pathGraph {1}) := by
    rw [hT0, hS1, erase1, w0, w1]
    omega
  exact ⟨Fin 3, inferInstance, inferInstance, pathGraph, inferInstance, pathWeight, 0, 1, {1},
    ehf, e01, pos, sub, indep_single 1, Finset.mem_singleton_self 1, hyp, gain, small, total⟩

end

end EHFPaper
