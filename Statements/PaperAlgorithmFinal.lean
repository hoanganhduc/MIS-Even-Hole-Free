import Statements.PaperAlgorithm
import Statements.PaperWheel
import Statements.PaperOrder

/-!
# The algorithm of Sections 3-4: one round, Proposition 4.13 and Theorem 1.1 (functional part)

`PaperAlgorithm` proves `stepProgress` (one round of the main loop), Proposition 4.13 and
the functional part of Theorem 1.1 (a run exists and every run returns a maximum independent
set; the time bound is in `CostStatements`) from Lemma 4.5 (`Statement.noHubSubset`) and
Theorem 4.10 (`Statement.order`); here these two hypotheses are discharged by
`noHubSubset_holds` (`PaperWheel`) and `order_holds` (`PaperOrder`).
-/

namespace EHFPaper

/-- paper.tex 344-346 and 1704. -/
theorem stepProgress_holds : Statement.stepProgress :=
  stepProgress_of noHubSubset_holds order_holds

/-- Proposition 4.13, paper.tex 1674-1680, functional part. -/
theorem correct_holds : Statement.correct :=
  correct_of noHubSubset_holds order_holds

/-- Theorem 1.1, paper.tex 277-280, functional part. -/
theorem mainTheorem_holds : Statement.mainTheorem :=
  mainTheorem_of noHubSubset_holds order_holds

end EHFPaper
