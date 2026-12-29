import Statements.PaperSec6
import Statements.PaperTreeDecomp

/-!
# Section 6.3.3: the neighbors in a bag of a component outside it

`Statement.bagNeighborsClique` (paper.tex 3427-3437), from `bag_neighbors_clique` of
`PaperTreeDecomp`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

/-- paper.tex 3427-3437. -/
theorem bagNeighborsClique_holds : Statement.bagNeighborsClique := by
  intro V _ _ G _ H ι _ D _ _ adh s C comp
  have key : IsComplete G (rim G (D.bag s) C) :=
    bag_neighbors_clique D (fun a b ab => adh a b ab) s comp
  intro u hu v hv ne
  obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
  have hu1' : u ∈ H ∩ setNbhd G C := hu1
  have hv1' : v ∈ H ∩ setNbhd G C := hv1
  have hu3 : u ∈ D.bag s ∩ setNbhd G C :=
    Finset.mem_inter.mpr ⟨hu2, (Finset.mem_inter.mp hu1').2⟩
  have hv3 : v ∈ D.bag s ∩ setNbhd G C :=
    Finset.mem_inter.mpr ⟨hv2, (Finset.mem_inter.mp hv1').2⟩
  exact key u hu3 v hv3 ne

end Sec6

end EHFPaper
