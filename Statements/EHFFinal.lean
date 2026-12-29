import Statements.PaperMain
import Statements.CostAll

/-!
# One theorem for the whole paper

`ehf_final` combines `all_paper_statements` (every formalized statement listed in `PaperMain`:
statements of Sections 1-4, 6 and 7 and the counting claims of Section 5) with
`all_cost_statements` (every formalized statement of the operation count of Section 5 listed in
`CostAll`). The operation counts are counts of steps of the program (`Eval` of `CostLang`);
`CostOps` defines the paper's operation count of a run (paper.tex 1725-1729), proves that it is at
most `(2W+6)` times the number of steps, and restates the main bounds in the paper's operations.
-/

namespace EHFPaper

/-- Every formalized statement listed in `PaperMain` and every formalized statement of the
operation count listed in `CostAll` (counted in program steps) hold. -/
theorem ehf_final : AllPaperStatements ∧ AllCostStatements :=
  ⟨all_paper_statements, all_cost_statements⟩

end EHFPaper
