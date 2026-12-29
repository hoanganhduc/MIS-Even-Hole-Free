import Statements.PaperSec6
import Statements.PaperWheel
import Statements.PaperOrder

/-!
# Two neighbors on a hole (paper.tex 2052-2053)

Proof of `Statement.twoOnHole`, the local form of Lemma 4.3(b), from `wheelParityB_holds`
applied to the graph `restrictTo G J` of `PaperOrder`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

/-- paper.tex 2052-2053. -/
theorem twoOnHole_holds : Statement.twoOnHole := by
  intro V _ _ G _ J p n c ehf hole cJ off two
  have ehf' := restrict_ehf G J ehf
  have rim' : Rim (restrictTo G J) Finset.univ p n :=
    ⟨hole.long, fun _ _ => Finset.mem_univ _, fun i j lt hj =>
      ⟨(hole.pair i j lt hj).1,
        (adj_in G J (hole.inside i (by omega)) (hole.inside j hj)).trans (hole.pair i j lt hj).2⟩⟩
  have same : rimNeighbors (restrictTo G J) p n c = rimNeighbors G p n c := by
    ext u
    rw [Wheel.mem_rim, Wheel.mem_rim]
    constructor
    · rintro ⟨i, hi, rfl, adj⟩
      exact ⟨i, hi, rfl, ((restrict_adj G J).mp adj).1⟩
    · rintro ⟨i, hi, rfl, adj⟩
      exact ⟨i, hi, rfl, (adj_in G J cJ (hole.inside i hi)).mpr adj⟩
  obtain ⟨u, w, uw, eq, adj⟩ := @wheelParityB_holds V _ _ (restrictTo G J) _ ehf' p n c rim' off
    (by rw [same, two]; omega) (by rw [same, two]; exact ⟨1, rfl⟩)
  rw [same] at eq
  have hu : u ∈ rimNeighbors G p n c := by
    rw [eq]; exact Finset.mem_insert_self _ _
  have hw : w ∈ rimNeighbors G p n c := by
    rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨i, hi, rfl, _⟩ := Wheel.mem_rim.mp hu
  obtain ⟨j, hj, rfl, _⟩ := Wheel.mem_rim.mp hw
  have edge : G.Adj (p i) (p j) := ((restrict_adj G J).mp adj).1
  have long := hole.long
  rcases (hole.adj hi hj).mp edge with h | h | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨i, hi, ?_⟩
    rw [eq, Nat.mod_eq_of_lt (by omega), h]
  · refine ⟨j, hj, ?_⟩
    rw [eq, Nat.mod_eq_of_lt (by omega), h, Finset.pair_comm]
  · refine ⟨j, hj, ?_⟩
    rw [eq, h1, Nat.mod_self, ← h0, Finset.pair_comm]
  · refine ⟨i, hi, ?_⟩
    rw [eq, h1, Nat.mod_self, ← h0]

end EHFPaper
