import Proof.OrderedGoal
import Statements.EHFFinal

/-!
# Main results

The main theorem of the paper, its explicit running-time bound, and the conjunction of all
formalized statements of the paper. Each declaration restates a theorem proved elsewhere in the
project; `Meta/AxiomsAudit.lean` prints their axioms.
-/

namespace MainResults

/-- Theorem 1.1 (`thm:main`), paper/paper.tex, lines 277-280.
"Maximum Independent Set can be solved in polynomial time on even-hole-free graphs. More
precisely, there is an algorithm that, for every `n`-vertex even-hole-free graph, finds a
maximum independent set in time polynomial in `n`."

`RootGoal.PGoal` (Specification/GoalContract.lean) asks for one total function on bitstrings,
computed by a finite machine of Mathlib's finite-stack Turing machine model in time polynomial in
the length of the input, whose output on the adjacency-matrix encoding of every even-hole-free
graph is the characteristic vector of a maximum independent set. The encoding of an `n`-vertex
graph has `n + 1 + n^2` bits. -/
theorem theorem_1_1 : _root_.RootGoal.PGoal :=
  EHFStack.ordered_mis_pgoal

/-- The explicit running time in the proof of Theorem 1.1 in Section 5, paper/paper.tex, lines
1913-1945: there is `c` such that on every even-hole-free graph with `n ≥ 1` vertices, a
program of the algorithm returns a
maximum independent set within `c n^3 (n+1)^(2L)` steps of its evaluation, with `L = 30223`; the
second conjunct gives the same bound for the operations counted in Section 5 (see
CORRESPONDENCE.md, “The operation-count model”). -/
theorem running_time :
    EHFPaper.CostStatement.mainTheorem ∧ EHFPaper.CostStatement.opsMainTheorem :=
  ⟨EHFPaper.Lang.mainTheorem_holds, EHFPaper.CostOps.opsMainTheorem_holds⟩

/-- Every formalized statement of the paper (`AllPaperStatements`) and the formalized
running-time statements of Section 5 (`AllCostStatements`); CORRESPONDENCE.md lists their fields. -/
theorem all_statements : EHFPaper.AllPaperStatements ∧ EHFPaper.AllCostStatements :=
  EHFPaper.ehf_final

end MainResults
