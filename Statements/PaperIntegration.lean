import Statements.PaperOrder
import Statements.PaperWheel

/-!
# The chosen subgraph is hub-free

Proof of `Statement.chosenHubFree` (paper.tex 1443) from Lemma 4.2 and Lemma 4.5.
-/

namespace EHFPaper

/-- paper.tex 1443 and 462: Lemma 4.2 (`minimal_cover`, OrderedGoal 2124) and the second
sentence of Lemma 4.5 (`noHubSubset_holds`, `PaperWheel`). -/
theorem chosenHubFree_holds : Statement.chosenHubFree :=
  chosenHubFree_of_noHubSubset noHubSubset_holds

end EHFPaper
