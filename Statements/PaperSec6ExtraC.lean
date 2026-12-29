import Statements.PaperSec6

/-!
# Further in-text assertions of Sections 6.2 and 6.3 (outside proofs)

The contact subpath `P(t)` (paper.tex 2976-2977), selecting an endpoint of each path (3268),
reflexivity of the conflict relation (3276), and the sum of the two bounds of
lem:endpointcover (3282).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

section ExtraCDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sec. 6.2.2, paper.tex 2976: the subpath `P(t)` of the path `p 0, …, p n` runs from position
`l` to position `r`: `p l` is the first and `p r` the last neighbor of `t` on the path. -/
def IsContactSubpath (p : ℕ → V) (n : ℕ) (t : V) (l r : ℕ) : Prop :=
  l ≤ r ∧ r ≤ n ∧ G.Adj t (p l) ∧ G.Adj t (p r) ∧ ∀ i ≤ n, G.Adj t (p i) → l ≤ i ∧ i ≤ r

end ExtraCDefs

namespace Statement

/-- paper.tex 2976-2977: a vertex with a neighbor on the path has exactly one contact subpath;
for two such vertices, `SubpathBefore` says that the subpath of the first ends before the
subpath of the second starts; and two disjoint subpaths are ordered one way or the other. -/
def contactSubpath : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ → V) (n : ℕ),
    (∀ t, SeesPath G t p n →
      ∃ l r, IsContactSubpath G p n t l r ∧
        ∀ l' r', IsContactSubpath G p n t l' r' → l' = l ∧ r' = r) ∧
    ∀ s t l r l' r', IsContactSubpath G p n s l r → IsContactSubpath G p n t l' r' →
      (SubpathBefore G p n s t ↔ r < l') ∧
      ((∀ i, l ≤ i → i ≤ r → l' ≤ i → i ≤ r' → False) →
        SubpathBefore G p n s t ∨ SubpathBefore G p n t s)

/-- paper.tex 3268: a set that contains at least one end of every `X`-`A` path of `G[J]` meets
every such path. -/
def endpointsSuffice : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J X A U : Finset V),
    (∀ (s e : V) (R : Route G J s e), IsSetPath G X A R → s ∈ U ∨ e ∈ U) →
      ∀ (s e : V) (R : Route G J s e), IsSetPath G X A R → ∃ i ≤ R.n, R.p i ∈ U

/-- paper.tex 3276: each pair conflicts with itself. -/
def conflictSelf : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V × V), ConflictPair G e e

/-- paper.tex 3282: the two bounds of lem:endpointcover add up to the bound 29 of lem:localhit:
the union of a set of independence number at most 14 and one of independence number at most 15
has independence number at most 29. -/
def boundsAddUp : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (UX UY : Finset V), alpha G UX ≤ 14 → alpha G UY ≤ 15 → alpha G (UX ∪ UY) ≤ 29

end Statement

/-- paper.tex 2976-2977. -/
theorem contactSubpath_holds : Statement.contactSubpath := by
  intro V _ _ G _ p n
  have before : ∀ s t l r l' r', IsContactSubpath G p n s l r →
      IsContactSubpath G p n t l' r' → (SubpathBefore G p n s t ↔ r < l') := by
    intro s t l r l' r' hs ht
    obtain ⟨lr, rn, _, adjR, allS⟩ := hs
    obtain ⟨lr', rn', adjL', _, allT⟩ := ht
    constructor
    · intro h
      exact h r rn l' (by omega) adjR adjL'
    · intro h i hi j hj ai aj
      have b1 := (allS i hi ai).2
      have b2 := (allT j hj aj).1
      omega
  constructor
  · intro t sees
    obtain ⟨i₀, hi₀, adj₀⟩ := sees
    obtain ⟨S, memS⟩ : ∃ S : Finset ℕ, ∀ i, i ∈ S ↔ i ≤ n ∧ G.Adj t (p i) := by
      refine ⟨(Finset.range (n + 1)).filter (fun i => G.Adj t (p i)), ?_⟩
      intro i
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h, a⟩
        exact ⟨by omega, a⟩
      · rintro ⟨h, a⟩
        exact ⟨by omega, a⟩
    have ne : S.Nonempty := ⟨i₀, (memS i₀).mpr ⟨hi₀, adj₀⟩⟩
    have hl := (memS _).mp (Finset.min'_mem S ne)
    have hr := (memS _).mp (Finset.max'_mem S ne)
    have low : ∀ i ≤ n, G.Adj t (p i) → S.min' ne ≤ i ∧ i ≤ S.max' ne := by
      intro i hi a
      have mem := (memS i).mpr ⟨hi, a⟩
      exact ⟨Finset.min'_le S i mem, Finset.le_max' S i mem⟩
    refine ⟨S.min' ne, S.max' ne,
      ⟨Finset.min'_le_max' S ne, hr.1, hl.2, hr.2, low⟩, ?_⟩
    intro l' r' h'
    obtain ⟨lr', rn', adjL', adjR', all'⟩ := h'
    have a1 := low l' (by omega) adjL'
    have a2 := low r' rn' adjR'
    have a3 := all' _ hl.1 hl.2
    have a4 := all' _ hr.1 hr.2
    exact ⟨by omega, by omega⟩
  · intro s t l r l' r' hs ht
    refine ⟨before s t l r l' r' hs ht, ?_⟩
    intro disj
    by_cases h1 : r < l'
    · exact Or.inl ((before s t l r l' r' hs ht).mpr h1)
    · by_cases h2 : r' < l
      · exact Or.inr ((before t s l' r' l r ht hs).mpr h2)
      · exfalso
        have lr := hs.1
        have lr' := ht.1
        rcases Nat.le_total l l' with h | h
        · exact disj l' h (by omega) le_rfl lr'
        · exact disj l le_rfl lr h (by omega)

/-- paper.tex 3268. -/
theorem endpointsSuffice_holds : Statement.endpointsSuffice := by
  intro V _ _ G _ J X A U ends s e R setPath
  rcases ends s e R setPath with h | h
  · exact ⟨0, Nat.zero_le _, by rw [R.first]; exact h⟩
  · exact ⟨R.n, le_rfl, by rw [R.last]; exact h⟩

/-- paper.tex 3276. -/
theorem conflictSelf_holds : Statement.conflictSelf := by
  intro V _ _ G _ e
  exact Or.inl (Or.inl rfl)

/-- paper.tex 3282. -/
theorem boundsAddUp_holds : Statement.boundsAddUp := by
  intro V _ _ G _ UX UY bx hy
  apply alpha_le G
  intro I sub ind
  have indX : Independent G (I ∩ UX) := fun x hx y hy =>
    ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have indY : Independent G (I ∩ UY) := fun x hx y hy =>
    ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have cx := card_le_alpha G (fun u hu => (Finset.mem_inter.mp hu).2) indX
  have cy := card_le_alpha G (fun u hu => (Finset.mem_inter.mp hu).2) indY
  have cover : I ⊆ (I ∩ UX) ∪ (I ∩ UY) := by
    intro u hu
    rcases Finset.mem_union.mp (sub hu) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h⟩)
  have c1 := Finset.card_le_card cover
  have c2 := Finset.card_union_le (I ∩ UX) (I ∩ UY)
  omega

end EHFPaper
