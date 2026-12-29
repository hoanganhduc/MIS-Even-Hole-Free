# Maximum Independent Set in Even-Hole-Free Graphs in Polynomial Time

**[Companion website](https://hoanganhduc.github.io/MIS-Even-Hole-Free/):** the pages of the paper with the Lean statement next to each formalized passage, and a page for each numbered statement.

## 1. Overview and pinned paper

This Lean project formalizes results from *Maximum Independent Set in Even-Hole-Free Graphs in Polynomial Time* by Duc A. Hoang ([arXiv:2612.42143](https://arxiv.org/abs/2612.42143)). A copy of the paper is in [paper/](paper/). Its source, [paper.tex](paper/paper.tex) and [refs.bib](paper/refs.bib), is the version submitted to arXiv as [version 1](https://arxiv.org/abs/2612.42143v1), except for changes that the PDF does not show, and [paper.pdf](paper/paper.pdf) is compiled from it. All paper references use this copy. Statement numbers, such as Theorem 1.1 or Lemma 4.5, and page numbers are those printed in [paper.pdf](paper/paper.pdf). Line numbers refer to [paper.tex](paper/paper.tex), where the comments `% lax begin <Lean name>` and `% lax end` link selected passages to Lean declarations. The [statement index](CORRESPONDENCE.md) quotes each statement from it.

An [independent set](paper/paper.tex#L230-L244) is a set of vertices no two of which are adjacent. A maximum independent set is one of largest size. A *hole* is a cycle of length at least four with no edge joining two nonconsecutive vertices of the cycle. An even-hole-free graph has no hole of even length. The paper [gives a polynomial-time algorithm](paper/paper.tex#L264-L280) for Maximum Independent Set on these graphs. An earlier [algorithm of Chudnovsky et al.](https://doi.org/10.1137/1.9781611978322.151) ran in quasipolynomial time. The [weighted problem](paper/paper.tex#L3649-L3653), in which the goal is to maximize the sum of the vertex weights, remains open on this class.

The algorithm [deletes vertices one at a time](paper/paper.tex#L340-L350), always leaving at least one maximum independent set intact. In a star with at least two leaves, deleting the center is safe because the leaves form a maximum independent set. Deleting a leaf would reduce the maximum size. Once no edge remains, the surviving vertices form a maximum independent set of the input graph.

To decide which endpoint of an edge to delete, the algorithm solves a smaller problem by [dynamic programming](paper/paper.tex#L534-L548). The [choice of the edge](CORRESPONDENCE.md#the-deletion-rule) gives the smaller graph a vertex ordering that keeps the tables polynomial in size. [Example 3.1](paper/paper.tex#L884-L908) and Figure 3 on [page 8](paper/paper.pdf#page=8) illustrate one iteration.

The project has two parts.

- [Proof/OrderedGoal.lean](Proof/OrderedGoal.lean) proves [Theorem 1.1](paper/paper.tex#L277-L280). The statement is defined in [Specification/](Specification/) and restated as [`MainResults.theorem_1_1`](MainResults.lean#L24).
- The 86 modules in [Statements/](Statements/) state and prove the 262 propositions listed in [CORRESPONDENCE.md](CORRESPONDENCE.md#detailed-index), including the explicit running-time bound of [Section 5](paper/paper.tex#L1714) in an operation-count model. `MainResults.all_statements` combines these proofs.

[MainResults.lean](MainResults.lean) contains the main results.

The Lean formalization is by Duc A. Hoang. It uses [Mathlib]. The project includes files and passages adapted from another project, listed with their authors in [NOTICE.md](NOTICE.md). [Section 10](#10-ai-use-disclosure) describes the use of AI.

## 2. Main results

| Declaration in `MainResults` | Result | External premise |
| --- | --- | --- |
| [`theorem_1_1`](MainResults.lean#L24) | A single Turing machine finds a maximum independent set of every even-hole-free graph in polynomial time, as required by [Theorem 1.1](paper/paper.tex#L277-L280). | None |
| [`running_time`](MainResults.lean#L33) | A separate program returns a maximum independent set of every even-hole-free graph with $$n\ge 1$$ vertices in at most $$c\,n^3(n+1)^{2L}$$ evaluation steps, where $$c$$ is independent of the graph and $$L=30223$$. The [operations counted in the paper](paper/paper.tex#L1725-L1729) satisfy a bound of the same form, possibly with a different constant. | None |
| [`all_statements`](MainResults.lean#L39) | All 262 propositions in [`AllPaperStatements`](Statements/PaperMain.lean#L240) and [`AllCostStatements`](Statements/CostAll.lean#L106) hold, including both bounds in `running_time`. | None. One [remark](#3-external-premises-and-their-provenance) is proved only as an implication. |

The first two rows concern different programs. The first gives a polynomial bound on machine steps without specifying its degree. The second gives an explicit bound of degree 60,449 for a graph algorithm. No theorem transfers that degree to the Turing machine. [Section 9](#9-running-time) explains what the second program counts.

Each of the 262 propositions occupies a named *field* in a Lean structure. Of these fields, 178 represent statements in the paper, 11 cover ten other cited results (the proper wheel theorem has two formulations), and 73 concern running time. A single numbered statement can have several fields.

[Challenge.lean](Challenge.lean) states only `MainResults.theorem_1_1`. The [comparator](comparator.json) checks this theorem. The [axiom audit](#5-faithfulness-and-trust-checks) covers all three theorems. [Section 4](#4-correspondence-and-scope) explains where the Lean statements differ from the wording of the paper.

[`RootGoal.PGoal`](Specification/GoalContract.lean#L172) requires one function on bit strings with two properties.

- [`PolyTime`](Specification/GoalContract.lean#L164) requires a single Turing machine that runs in polynomial time on every input, with a finite alphabet for each stack.
- [`MaximumOutput`](Specification/GoalContract.lean#L156) requires the output on every [encoded even-hole-free graph](CORRESPONDENCE.md#graph-encoding) to be the [characteristic vector](Specification/GoalContract.lean#L133) of a maximum independent set, with one bit per vertex. The output on other inputs is unrestricted.

The project proves that such an algorithm exists. It does not provide an executable solver.

## 3. External premises and their provenance

The three theorems of `MainResults` have no external hypotheses. In particular, none takes a published graph theorem as an assumption. The [definitions and diagrams](paper/paper.pdf#page=6) on pages 6–7 introduce the graph configurations used here. A *clique* is a set of pairwise adjacent vertices. An [atom](paper/paper.tex#L770-L774) has no clique whose removal leaves two or more components. A [chordal graph](paper/paper.tex#L254) has no hole.

The modules in [Statements/](Statements/) also prove the following results cited in the paper.

- the [observation of Chudnovsky and Seymour on wheels](https://doi.org/10.1016/j.jctb.2023.02.009) ([Lean proof](Statements/PaperWheel.lean#L782));
- the [proper wheel theorem](https://doi.org/10.1016/j.jctb.2022.05.009) for even-hole-free graphs in the [form quoted in the paper](https://doi.org/10.1090/tran/9807), used in the proof of [Lemma 4.4](paper/paper.tex#L1322-L1331) ([Lean proof](Statements/PaperWheel.lean#L841));
- the [connector lemma](https://doi.org/10.1287/moor.2021.0302) of [Abrishami et al.](https://doi.org/10.1016/j.jctb.2023.10.005) for three pairwise nonadjacent vertices, as [restated by Chudnovsky et al.](https://doi.org/10.1137/1.9781611978322.151) ([Lean proof](Statements/PaperSec6Proofs.lean#L1050));
- the theorems of [Wagon](https://doi.org/10.1016/0095-8956(80)90093-3) ([Lean proof](Statements/PaperCliques.lean#L399)) and of [Farber](https://doi.org/10.1016/0012-365X(89)90268-9) ([Lean proof](Statements/PaperCliques.lean#L461)), and the [inequality of Motzkin and Straus](https://doi.org/10.4153/CJM-1965-053-6) ([Lean proof](Statements/PaperCliques.lean#L620)) in the form the paper quotes;
- [clique pasting](https://doi.org/10.1007/978-3-662-70107-2) ([Lean proof](Statements/PaperTreeDecomp.lean#L1067));
- the [decomposition into atoms](https://doi.org/10.1016/0012-365X(85)90051-2) ([Lean proof](Statements/PaperTreeDecomp.lean#L1089)), and the [construction of tree decompositions from atoms](https://doi.org/10.1007/978-3-662-70107-2) ([Lean proof](Statements/PaperTreeDecomp.lean#L1093));
- the [tree decomposition of a chordal graph into cliques](https://doi.org/10.1007/978-3-662-70107-2) ([Lean proof](Statements/PaperTreeDecomp.lean#L1097));
- the [standard properties of tree decompositions](https://doi.org/10.1007/978-3-662-70107-2) in Lemma 2.1, whose fields are counted among the statements of the paper ([Lean proof](Statements/PaperTreeDecomp.lean#L1055)).

One remark in [Section 1.3](paper/paper.tex#L357-L361) is conditional in Lean. Suppose we remove vertices in a fixed order. For each remaining component, we ask how many of its neighbors among the removed vertices can be pairwise nonadjacent. [Theorem 4.10](paper/paper.tex#L1546-L1549) gives a constant bound for the smaller graphs used by the algorithm. This bound [keeps the number of table entries polynomial](paper/paper.tex#L470-L477). The remark says that no such constant works for all even-hole-free graphs, even if each graph has its own ordering.

The [Lean proof](Statements/PaperIntroFactsB.lean#L101) of [`Statement.noUniformOrdering`](Statements/PaperIntroFactsB.lean#L45) assumes that even-hole-free graphs have unbounded tree-independence number. This [unboundedness result](CORRESPONDENCE.md#the-ordering-bound) follows from the [layered wheels of Sintiari and Trotignon](https://doi.org/10.1002/jgt.22666) and a [lemma of Dallard, Milanič and Štorgel](https://doi.org/10.1016/j.jctb.2023.10.006). The project does not prove it. Neither Theorem 1.1 nor the explicit running-time bound uses the remark or its hypothesis.

## 4. Correspondence and scope

[CORRESPONDENCE.md](CORRESPONDENCE.md) maps all 42 numbered statements to Lean. The [detailed index](CORRESPONDENCE.md#detailed-index) lists the 262 propositions in the order of the paper, each with its source lines, Lean statement and proof. It also identifies three facts about the program that the paper does not state.

The [proof guide](CORRESPONDENCE.md#the-proof-of-theorem-11-in-prooforderedgoallean) relates the steps of the paper's algorithm to [Proof/OrderedGoal.lean](Proof/OrderedGoal.lean). Some intermediate statements differ. [Proof/CoveredHub.lean](Proof/CoveredHub.lean) proves the [loaded pyramid part of Lemma 4.5](CORRESPONDENCE.md#the-loaded-pyramid-in-lemma-45) using the paper's definitions.

The fields were written to cover every numbered statement, every numbered equation that asserts a fact, every definition, and every mathematical sentence outside proofs. Steps inside a proof, and sentences that outline the proof that follows, are covered by the Lean proof of the enclosing statement.

The historical discussion, the alternative algorithm mentioned in [Remark 3.2](paper/paper.tex#L1027) and the comparison of wheel conventions in [Section 2](paper/paper.tex#L622) are outside the formalization. Some contextual results, including Farber’s bound, have Lean proofs. The only formalized claim from the figures is [the description of the two components in Figure 3](Statements/PaperStatements.lean#L853).

For a restated statement, the index gives the lines of the statement and of its restatement. The restatement of Lemma 4.8 in [Section 6.4](paper/paper.tex#L3614-L3616) has its own field, [`Statement.globalHitRestated`](Statements/PaperSec6.lean#L798). The open questions in [Section 7](paper/paper.tex#L3646-L3649) state no result and are not formalized.

The comparison with the paper examined coverage and the meaning of each statement. The Lean statements were written to preserve the order of quantifiers, with no stronger hypotheses and no weaker conclusions. Two cases need qualification.

- [`Statement.noUniformOrdering`](Statements/PaperIntroFactsB.lean#L45) gives the conditional result explained in [Section 3](#3-external-premises-and-their-provenance).
- [Section 5 of the paper](paper/paper.tex#L1908) bounds the time spent initializing entries and comparing choices. [`CostStatementB.initAndChoices`](Statements/CostTabProps.lean#L148) gives separate bounds for initialization at the roots, the work on one entry beyond its searches, and the number of entries times the cost per entry. It does not combine these costs for a single run. [`CostStatement.tablePasses`](Statements/CostStatements.lean#L206) bounds the whole run, including this work.

The [notes on interpretation](CORRESPONDENCE.md#notes-on-interpretation) explain the two formulations of the proper wheel theorem, the role of bag enumeration, the weighted counterexample and the arithmetic claim about the degree.

The program in `running_time` differs from the paper in [the order of some lists and two searches](CORRESPONDENCE.md#differences-from-the-papers-literal-procedures). Lean proves that it computes the same objects within the stated bounds.

## 5. Faithfulness and trust checks

The [generator](scripts/gen_correspondence.py) reads the numbered statements and the marks from [paper/paper.tex](paper/paper.tex) and the declarations from the Lean files. It stops if a mark names no declaration of the project, if a numbered statement has neither a mark nor a note, or if the quotation of a main result in [Challenge.lean](Challenge.lean) differs from the paper. The other comments of the challenge files are not checked. The numbers and labels must also agree with [an independent list](scripts/expected_paper_labels.tsv), which guards against silent removals. The page numbers come from this list. The index records representation choices for readers comparing the paper with Lean. Checking the numbers and quotations does not establish semantic equivalence.

[The audit](Meta/AxiomsAudit.lean) prints the axiom dependencies of the main results and of every declaration that the paper marks. It covers 3,030 declarations, including all 2,766 public theorems. Each main result must use exactly `propext`, `Classical.choice` and `Quot.sound`. The remaining declarations may use any subset. An explicit premise is part of the type and does not appear in this list of axioms.

| Check | What the result tells a reader |
| --- | --- |
| Check | What the result tells a reader |
| --- | --- |
| Comparator | The project proves the statement in `Challenge.lean` with matching definitions. Here this comparison covers Theorem 1.1 alone. |
| Axiom audit | The report lists the logical axioms used by each audited declaration. The audit does not prove the hypothesis of a conditional theorem. |
| Kernel check | Lean rechecks the compiled proofs of all three results and their dependencies. The [default build targets](lakefile.toml) include `MainResults`. |
| Inventory and source scan | The inventory accounts for the Lean files. The scan looks for proof placeholders such as `sorry` and commands such as `native_decide` that use native computation. Unusual syntax can escape the scan. |
| Correspondence | The generator checks labels, quotations and links. A reader still needs to compare the mathematical meaning. |

The generator checks the SHA-256 digest of the reviewed TeX source when updating the [detailed index](CORRESPONDENCE.md#detailed-index). The [additional source scan](scripts/lean_scan.py) checks the libraries, copied definitions and audit for commands that execute code and for unrecognized syntax. [Meta/SiteFacts.lean](Meta/SiteFacts.lean) is outside this scan.

[Challenge.lean](Challenge.lean) states exactly the theorems listed in [comparator.json](comparator.json) without their proofs, and the files in [Challenge/](Challenge/) repeat every definition of this project behind these statements. They import only [Mathlib], so the claims can be read there without the rest of the project. `lake comparator` checks that `MainResults` proves the same statements, that the definitions on both sides agree, that the proofs use only the three axioms above, and that the Lean kernel accepts them. The [configuration](comparator.json) lists the theorems and the permitted axioms. Whether the definitions express the notions of the paper is again left to the reader.

The inventory check follows imports from the default targets, the two modules in [Meta/](Meta/) and `Challenge.lean`. It also checks the libraries of the [Lake configuration](lakefile.toml) and that the challenge and the project do not import each other. The source scan rejects `sorry`, `sorryAx`, `admit`, `axiom` declarations and `native_decide` outside comments and strings. The only exceptions are the placeholder proofs in `Challenge.lean`. The scan reads only the source text and can miss unusual forms, such as code inside an interpolated string (`s!"…{…}…"`). On the compiled default targets, `lake check` replays the public declarations and everything they use through the kernel and rejects every use of an axiom other than the three above.

## 6. Build instructions

The build needs Linux with Bash, Git, `nice` and `ionice`, [elan](https://github.com/leanprover/elan), Python 3.11 or later and network access for the first download. The scripts use only the Python standard library.

The [toolchain](lean-toolchain) selects Lean 4.35.0. The [manifest](lake-manifest.json) pins [Mathlib] at [`56a005855ea17e0b0958f73ec801ae140b0a1679`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and fixes its dependencies. The [Lake configuration](lakefile.toml) passes `-DmaxErrors=0` (report every error), `-DmaxRecDepth=4096` and a thread stack of 32 MB (`-s32768`) to Lean. The following commands run from the project root. Here `lake exe cache get` downloads the prebuilt [Mathlib] files. Without it, `lake build` compiles [Mathlib] from source, which is very slow.

```bash
set -eo pipefail
lake exe cache get
nice -n 19 ionice -c3 lake build
nice -n 19 ionice -c3 lake build Meta.AxiomsAudit 2>&1 | \
  python3 scripts/check_axioms.py
python3 scripts/check_inventory.py
python3 scripts/check_axioms.py --scan
python3 scripts/gen_correspondence.py --check
```

Two further checks require a working [Bubblewrap](https://github.com/containers/bubblewrap) sandbox. The first replays the default targets through the kernel, and the second compares `MainResults` with `Challenge.lean`:

```bash
nice -n 19 ionice -c3 lake check
nice -n 19 ionice -c3 lake comparator --config comparator.json
```

To regenerate the index after a change of the marks, run `python3 scripts/gen_correspondence.py` without `--check`.
To regenerate the audit after a change to the set of declarations it covers, run `python3 scripts/check_axioms.py --write-audit`.

## 7. Layout

| Path | Contents |
| --- | --- |
| [paper/](paper/) | The paper: source and compiled PDF |
| [Specification.lean](Specification.lean), [Specification/](Specification/) | Graphs, holes, independent sets, the input encoding, the time model and the statement of Theorem 1.1 |
| [Proof.lean](Proof.lean), [Proof/](Proof/) | The proof of Theorem 1.1, and the loaded pyramid part of Lemma 4.5 |
| [Statements.lean](Statements.lean), [Statements/](Statements/) | The statements of the paper and the running-time statements, with their proofs; [EHFFinal.lean](Statements/EHFFinal.lean) proves their conjunction |
| [MainResults.lean](MainResults.lean) | Theorem 1.1, the explicit time bound and the conjunction of the two collections |
| [Challenge.lean](Challenge.lean), [Challenge/](Challenge/) | The statements listed in [comparator.json](comparator.json) without proofs, and the definitions behind them |
| [Meta/](Meta/), [scripts/](scripts/) | Axiom audit, inventory, source scan and correspondence checks, and the program that prints the data for a companion website |
| [site/](site/) | Website builder, browser checks and locked JavaScript dependencies |
| [CORRESPONDENCE.md](CORRESPONDENCE.md) | Statement index: each paper statement with its Lean declarations |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain), [comparator.json](comparator.json) | Build, dependency and comparator configuration |
| [LICENSE](LICENSE), [NOTICE.md](NOTICE.md), [licenses/](licenses/) | Licence, third-party components and their licence texts |
| [CITATION.cff](CITATION.cff), [formalization.yaml](formalization.yaml) | Citation and project metadata |

The default targets of the [Lake configuration](lakefile.toml) import every module except those in [Meta/](Meta/) and the challenge.

## 8. CI

[Verify](.github/workflows/verify.yml) runs only when someone starts it, for example from the Actions tab. It uses read-only repository permissions and the [Mathlib] cache. It first removes unused preinstalled software from the runner to free disk space, installs Bubblewrap and lifts the runner's restriction on unprivileged user namespaces, which Bubblewrap needs. It then runs `lake check`, `lake comparator` and the separate axiom audit, saves the statement and docstring of each marked declaration for a companion website, and runs the inventory and source checks and the correspondence check. The comparator, the audit and the saving run only if `lake check` succeeds, and the other three checks run even if it fails. The `verification` artifact contains `verification.json` and, when available, the printed axioms and the saved statements. `verification.json` records the commit, the workflow run and attempt, the outcome of each step from the checkout to the correspondence check, the status of `lake check`, and a SHA-256 digest of the files in the working directory at the end of the run, without `.git`, `.lake`, caches and logs. The digest is `null` if the checkout fails.

The **Build site** job uses the `verification` artifact from that run and checks out the same commit. It builds the Visual and Lean views with [the website builder](site/build_site.py) and tests the pages in Chrome. The home page links to the run that produced the results. A failed check can appear on the site if the data needed to build it are available. If the Lean statements or axiom report are missing, the build stops. After the browser checks pass, the website is available for download as the `site` artifact. Publication on GitHub Pages is a separate step.

## 9. Running time

[Section 5 of the paper](paper/paper.tex#L1714) counts graph operations. For example, testing whether two vertices are adjacent counts as one operation. The machine in `theorem_1_1` works on bits, so its steps measure a different cost.

The [operation-count model](CORRESPONDENCE.md#the-operation-count-model) explains how [CostOps.lean](Statements/CostOps.lean) relates the steps of the separate program in `running_time` to the [operations counted in the paper](paper/paper.tex#L1725-L1729). The [charges per step](CORRESPONDENCE.md#from-steps-to-operations) depend on how the program represents values. Whether they match the paper's model is a question for the reader.

The bound $$c\,n^3(n+1)^{2L}$$ has degree $$2L+3=60449$$ because [Equation (2)](paper/paper.tex#L939-L942) sets $$L=30223$$. The [concluding remarks](paper/paper.tex#L3635-L3644) explain the two factors of $$(n+1)^L$$. One bounds the number of sets of forbidden vertices stored at a vertex. The other bounds the number of stored sets a search may examine. This polynomial bound settles the complexity question. The algorithm is far from practical.

## 10. AI-use disclosure

The Lean formalization was written mainly with OpenAI Codex, using the models gpt-6.2-astra and gpt-6.3-astra, and with Claude Code, using the models claude-fable-5-2 and claude-opus-5-5.

## 11. Citation

To cite the paper:

```bibtex
@misc{Hoang2026,
  author        = {Duc A. Hoang},
  title         = {{Maximum Independent Set in Even-Hole-Free Graphs in Polynomial Time}},
  year          = {2026},
  eprint        = {2612.42143},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DS}
}
```

To cite the Lean formalization:

```bibtex
@misc{Hoang2026Lean,
  author       = {Duc A. Hoang},
  title        = {{Lean formalization of Maximum Independent Set in Even-Hole-Free Graphs in Polynomial Time}},
  year         = {2026},
  howpublished = {\url{https://github.com/hoanganhduc/MIS-Even-Hole-Free}}
}
```

[CITATION.cff](CITATION.cff) gives the same citations in machine-readable form. [formalization.yaml](formalization.yaml) describes the project in the [formalization.yaml v0.4 format](https://github.com/mathlib-initiative/formalization.yaml).

## 12. Licence

The project uses the [Apache License 2.0](LICENSE). The copy of the paper in [paper/](paper/) uses [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The Python programs in [site/](site/) use [GPL-3.0-or-later](site/COPYING). [NOTICE.md](NOTICE.md) lists the third-party components and their licence texts.

[Mathlib]: https://github.com/leanprover-community/mathlib4
