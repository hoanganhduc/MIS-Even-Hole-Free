import Challenge.GoalContract

/-!
# Statements checked by the comparator

This file states exactly the theorems selected in `comparator.json` from `MainResults`, each with `sorry` in place of its proof.
The files in `Challenge/` repeat every definition of this project that these statements use.
They import nothing from the project, so they can be read on their own.

`lake comparator --config comparator.json` compares this file with `MainResults`. The
configuration names all theorems below. The comparison succeeds only if

* every theorem below is proved in `MainResults` with the same statement;
* every definition behind the statements has the same type and the same body on both sides;
* the proofs use no axioms except `propext`, `Quot.sound` and `Classical.choice`;
* the Lean kernel accepts the proofs.

This file and its imports specify the claims covered by the comparison.
The comparison ignores comments and the names of bound variables. Whether the definitions express the
notions of the paper remains a question for the reader. The `sorry`s here are intentional. No other
file of the project imports this one or contains a `sorry`.

## How to read the statements

* The only theorem selected for comparison is `MainResults.theorem_1_1`.
* `RootGoal.PGoal` asks for one total function on bit strings. On a valid input it returns the
  characteristic vector of a maximum independent set. Its output on other inputs is unrestricted.
* `RootGoal.LabeledGraph` uses an adjacency matrix on the vertices `Fin n`. The encoding starts with
  `n` ones and a zero, followed by the matrix in row-major order. Its length is `n + 1 + n^2`.
* `EHFInterfaces.EvenHoleFree` excludes each induced even cycle of length at least four.
  `RootGoal.MaximumOutput` compares the output set with every independent set of the input graph.
* `RootGoal.PolyTime` uses Mathlib's Turing machines with a finite alphabet on each stack and a
  single polynomial time bound in the length of the input.
* No published result appears as a hypothesis.
-/

namespace MainResults

/-- **Theorem 1.1** (`thm:main` in paper/paper.tex).
“\mis{} can be solved in polynomial time on even-hole-free graphs.
More precisely, there is an algorithm that, for every $n$-vertex even-hole-free graph, finds a maximum independent set in time polynomial in $n$.”

Here `\mis` denotes Maximum Independent Set. Polynomial time in the encoding length gives
polynomial time in the number of vertices. The statement specifies no particular degree. -/
theorem theorem_1_1 : _root_.RootGoal.PGoal := by
  sorry

end MainResults
