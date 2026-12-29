#!/usr/bin/env python3
"""Generate the statement index from the paper and the marked Lean declarations.

The comments `% lax begin <Lean name>` and `% lax end` in paper/paper.tex enclose the passage that a
declaration formalizes. Adapted from scripts/gen_correspondence.py of TSTJ-Small-Treewidth by Niranka
Banerjee and Duc A. Hoang (https://github.com/hoanganhduc/TSTJ-Small-Treewidth, commit 9dfc970,
Apache-2.0).
"""

import argparse
import csv
from dataclasses import dataclass
from itertools import zip_longest
import re
from string import ascii_uppercase
from urllib.parse import quote

from check_inventory import ROOT, declarations, library_declarations

# Settings of the paper. In every repository, the rest of this file is the same.
# The numbered environments of the paper. The script stops at one that a .tex file declares and that is missing here,
# but it cannot see one that the document class or a .sty file declares. Each statement needs a \label; where the paper
# has none, add one to paper/paper.tex.
KINDS = ("theorem", "lemma", "proposition", "corollary", "definition", "remark", "example")
# The script counts them as LaTeX does, from \newtheorem, \declaretheorem, \newaliascnt, \numberwithin, \counterwithin,
# \counterwithout and the headings in the .tex files. It does not read the document class or .sty files. Where it stops
# at something that it cannot count, or gives a number that the PDF does not print, set COUNTED to False: the
# numbers are then those that are copied from the PDF into scripts/expected_paper_labels.tsv. A claim that is counted
# afresh in each proof gets a number such as "1 of Lemma 5" there.
COUNTED = True
# By label: the published results that the Lean statement takes as hypotheses. Each main result needs an entry, "None"
# included; a main result at no numbered statement has it by its Lean name. The index says "None" for the others.
HYPOTHESES = {'thm:main': 'None'}
# By label: how the Lean declarations differ from the statement. A statement without a mark needs a note that says why.
NOTES = {'thm:main': 'The comparator checks `theorem_1_1` on bit strings. For the graph algorithm, '
                     '`mainTheorem` gives correctness, `polynomialTime` bounds evaluation steps and '
                     '`opsPolynomialTime` bounds the operations counted in the paper.',
 'lem:td-facts': 'The three parts and their conjunction have separate Lean declarations.',
 'lem:wheel': 'The proper wheel theorem is used only for even-hole-free graphs.',
 'rem:td': 'The statements about the decomposition are formalized. The alternative algorithm mentioned in '
           'the remark is outside the scope of the formalization.',
 'lem:connector': 'The paper uses the connector lemma for three pairwise nonadjacent vertices.',
 'lem:globalhit': 'The version in Section 6.4 has its own field in the detailed index.'}
# By the first Lean name marked there: what each marked passage outside the numbered statements is about.
PASSAGES = {'EHFInterfaces.Independent': 'Independent sets',
 'EHFPaper.IsHole': 'A hole is an induced cycle on at least four vertices.',
 'EHFInterfaces.EvenHoleFree': 'Even-hole-free graphs',
 'RootGoal.MaximumOutput': 'The output of Maximum Independent Set',
 'EHFPaper.Statement.maxWeightSpec': 'The weight of an independent set is the sum of its vertex weights. With all '
                                     'weights equal to one, maximizing weight is the same as maximizing size.',
 'EHFPaper.Statement.chordalEvenHoleFree': 'Every chordal graph is even-hole-free.',
 'EHFPaper.Statement.oddCycle': 'An odd cycle of length at least five (the whole graph is the cycle `p 0, …, '
                                'p (n-1)`) is even-hole-free and is not chordal.',
 'EHFPaper.Statement.starCutsetChar': 'A star cutset disconnects the graph when removed and contains a vertex '
                                      'adjacent to every other vertex in the cutset.',
 'EHFPaper.Statement.capChar': 'A hole `p 0, …, p (n-1)` and an outside vertex form a cap exactly when the vertex '
                               'has just two neighbors on the hole and they are consecutive.',
 'EHFPaper.Statement.shortestCycleEvenHole': 'In an even-hole-free graph the union of two independent sets induces '
                                             'a forest, since a shortest cycle in their union would be an even '
                                             'hole.',
 'EHFPaper.treeIndependenceNumber': 'The minimum, over tree decompositions, of the largest independence '
                                    'number of a bag.',
 'EHFPaper.Statement.independentSubsetCount': 'If $$\\alpha(B) \\le b$$, every independent subset of $$B$$ '
                                              'has at most $$b$$ vertices and $$B$$ has at most $$(\\vert B '
                                              '\\vert+1)^b$$ independent subsets '
                                              '(`EHFInterfaces.independentFamily`).',
 'EHFPaper.Statement.stepProgress': 'In a graph with an edge a round of the main loop is possible (for an '
                                    'even-hole-free input), it deletes one vertex, and this vertex is an end '
                                    'of an edge.',
 'EHFPaper.Statement.starExample': 'In a star with center $$x$$ and at least two leaves, deleting $$x$$ '
                                   'keeps the independence number and deleting a leaf decreases it.',
 'EHFPaper.Statement.unionAvoidsPair': 'For adjacent $$x$$, $$r$$, the set $$U(x,r)$$ contains neither $$x$$ '
                                       'nor $$r$$.',
 'EHFPaper.Statement.noUniformOrdering': 'If even-hole-free graphs have unbounded tree-independence number, '
                                         'then for each constant $$b$$ there is an even-hole-free graph '
                                         'with no ordering of prefix bound $$b$$.',
 'EHFPaper.Statement.noLossWitness': 'For adjacent $$x$$, $$r$$, if $$\\alpha(U(x,r) \\setminus N(r)) = '
                                     '\\alpha(U(x,r))$$, some independent set containing $$r$$ is at least '
                                     'as large as every independent set containing $$x$$.',
 'EHFPaper.Statement.strictExchange': 'In an even-hole-free graph, if $$\\alpha(U(x,r) \\setminus N(r)) < '
                                      '\\alpha(U(x,r))$$, then for every independent $$T \\subseteq N(x)$$ '
                                      'containing $$r$$, $$h(T \\setminus \\{r\\}) \\ge h(T) + 1$$, where `h '
                                      '= EHFExchange.completion`.',
 'EHFPaper.Statement.pathParity': 'In an even-hole-free graph, an induced path joining two nonadjacent '
                                  'neighbors of $$x$$ with interior outside $$N[x]$$ has odd length.',
 'EHFPaper.Statement.chosenPairExists': 'A graph with an edge has exactly one ordered pair of adjacent '
                                        'vertices minimizing $$(\\vert U(x,r) \\vert, x, r)$$ '
                                        'lexicographically.',
 'EHFPaper.Statement.coveredOrSmaller': 'In an even-hole-free graph, a vertex of $$U(x,r)$$ that is not '
                                        "covered in $$G[U \\cup N(U) \\cup \\{x\\}]$$ gives a pair $$(x', "
                                        "r')$$ of adjacent vertices with $$U(x',r') \\subsetneq U(x,r)$$.",
 'EHFPaper.Statement.exampleHub': 'The graph of Example 3.1 is not hub-free: $$9$$ is the center of a proper '
                                  'wheel.',
 'EHFPaper.Statement.prefixKeyCount': 'If a component $$C$$ of $$H - X$$ has $$\\alpha_H(N_H(C)) \\le L$$, '
                                      'the independent sets of deleted vertices (subsets of $$X$$) forbid at '
                                      'most $$(n+1)^L$$ different sets of vertices of $$C$$, where $$n$$ is '
                                      'the number of vertices of $$G$$.',
 'EHFPaper.Statement.treeIndependenceBound': 'A hub-free even-hole-free graph $$G[U]$$ has a tree '
                                             'decomposition whose bags have independence number at most $$L '
                                             '+ 1$$, so its tree-independence number is at most $$L + 1$$.',
 'EHFPaper.Statement.initialBoundary': 'Initially no vertex is deleted, so $$N_H(C) = \\varnothing$$ for '
                                       'every component $$C$$ of $$H$$.',
 'EHFPaper.Statement.freshBound': "While ordering a hub-free even-hole-free graph, each remaining component's "
                                  'neighborhood has independence number at most $$L$$. The bound is $$2K+1$$ when '
                                  'the procedure needs a new separator for that component.',
 'EHFPaper.Statement.heavyBramble': 'If $$B \\subseteq J$$ and $$\\alpha(B) \\le 2K+1$$, the connected sets '
                                    '$$Y$$ of $$G[J]$$ with $$\\alpha(Y \\cap B) > K$$ form a bramble.',
 'EHFPaper.Statement.heavyHitIffBalanced': 'A subset of $$J$$ meets every connected set $$Y$$ of $$G[J]$$ '
                                           'with $$\\alpha(Y \\cap B) > K$$ exactly when it is a balanced '
                                           'separator for $$B$$.',
 'EHFPaper.Statement.localhitCenter': 'Adding $$a$$ to a subset of its neighbors of independence number at most two '
                                      'preserves this bound and hits every member containing $$a$$.',
 'EHFPaper.Statement.noFourCycle': 'An even-hole-free graph has no induced cycle of length four.',
 'EHFPaper.Statement.subtreeDescendants': 'The vertex set of the subtree of $$v$$ in the forest is $$D_v$$.',
 'EHFPaper.Statement.externalChoices': 'The members of $$\\mathcal{P}_v$$ are the sets of vertices of '
                                       '$$D_v$$ forbidden by the independent sets $$I$$ of $$H$$ outside '
                                       '$$D_v$$, and an independent set $$J \\subseteq D_v$$ is compatible '
                                       'with $$I$$ exactly when it avoids the set forbidden by $$I$$.',
 'EHFPaper.Statement.completeConventions': 'Two disjoint sets are complete to one another if every vertex in one is '
                                           'adjacent to every vertex in the other, and anticomplete if no edge '
                                           'joins them.',
 'EHFPaper.Statement.alphaEmpty': '$$\\alpha_G(\\varnothing) = 0$$.',
 'EHFPaper.Statement.subpathIsPath': 'For two vertices `u = p i`, `v = p j` of an induced path $$P$$, the '
                                     'subpath $$uPv$$ is an induced path from $$u$$ to $$v$$, in either '
                                     'direction, and its vertices are the vertices of $$P$$ between the two '
                                     'positions.',
 'EHFPaper.Statement.inducedEvenHoleFree': 'Every induced subgraph of an even-hole-free graph is '
                                           'even-hole-free.',
 'EHFPaper.Statement.prismNearPrism': 'Every prism is a near-prism.',
 'EHFPaper.Statement.hubInduced': 'A vertex that is a hub in an induced subgraph is a hub in every larger '
                                  'induced subgraph.',
 'EHFPaper.Statement.hubFreeInduced': 'Every induced subgraph of a hub-free graph is hub-free.',
 'EHFPaper.Statement.atomConnected': 'Every atom is connected.',
 'EHFPaper.Statement.unionBoundary': 'Every vertex outside $$U(x,r)$$ with a neighbor in $$U(x,r)$$ is '
                                     'adjacent to $$x$$.',
 'EHFPaper.CostStatement.mainLoopBody': 'The main loop deletes an endpoint of an edge at each iteration until no '
                                        'edge remains. The step bound depends on the length of the list used to '
                                        'limit the number of iterations.',
 'EHFPaper.Statement.emptyUnion': 'The empty graph has a maximum independent set avoiding $$A$$.',
 'EHFPaper.Statement.exampleComponents': '$$G[U(9,0)]$$ has the two components $$\\{1,2\\}$$ and '
                                         '$$\\{7,8\\}$$.',
 'EHFPaper.Cited.farber': 'In a graph with no induced four-cycle the number of maximal cliques is at most '
                          'quadratic in the order. Cited from '
                          '[Farber](https://doi.org/10.1016/0012-365X(89)90268-9).',
 'EHFPaper.Statement.familyNonMaximal': 'The family $$\\mathcal{C}(J)$$ may contain cliques that are not '
                                        'maximal: for every nonempty $$J$$ it contains one (the empty set, '
                                        'added by rule (3)).',
 'EHFPaper.CostStatement.degree': '$$K = 23\\big(c(29) + c(2)\\big) = 10074$$, $$L = 3K + 1 = 30223$$, $$2L '
                                  '+ 3 = 60449$$, and $$n^3(n+1)^{2L}$$ is the value at $$n$$ of a '
                                  'polynomial of degree 60449.',
 'EHFPaper.Statement.chosenBlockSmall': 'If $$H[D \\cup N_H(D)]$$ has no induced four-cycle and the search '
                                        'chooses the new set $$T$$ in a nonempty set $$D \\subseteq U$$, '
                                        'then $$T$$ is a nonempty subset of $$D$$ and $$\\alpha_H(T) \\le '
                                        'K$$.',
 'EHFPaper.CostStatement.orderingFailureExclusive': 'A failing run and a successful run of the ordering '
                                                    'procedure exclude each other.',
 'EHFPaper.Statement.childrenPartition': 'The child subtrees at $$v$$ partition $$D_v\\setminus\\{v\\}$$ into '
                                         "components. Each child's boundary is contained in $$B_v\\cup\\{v\\}$$.",
 'EHFPaper.Statement.uniqueParent': 'Every vertex that is not a root has exactly one parent, and every '
                                    'parent precedes its children.',
 'EHFPaper.Statement.leafTable': 'At a leaf $$v$$ of the forest, $$D_v = \\{v\\}$$; if $$v \\in P$$ the '
                                 'empty set is the maximum independent set of $$H[D_v \\setminus P]$$ and '
                                 'avoids $$A$$; otherwise the only one is $$\\{v\\}$$, which avoids $$A$$ '
                                 'exactly when $$v \\notin A$$.',
 'EHFPaper.Statement.emptyUnionIff': 'For adjacent $$x$$, $$r$$, $$U(x,r) = \\varnothing$$ if and only if '
                                     '$$N[r] \\subseteq N[x]$$.',
 'EHFPaper.Statement.replaceEndpoint': 'If $$N[r] \\subseteq N[x]$$, replacing $$x$$ by $$r$$ in an '
                                       'independent set containing $$x$$ gives an independent set.',
 'EHFPaper.Statement.cancel': 'Without subtraction: for adjacent $$x$$, $$r$$, $$U = U(x,r)$$ and $$h(T) = '
                              '\\alpha(R \\setminus N(T))$$ '
                              '([`EHFExchange.completion`](Proof/OrderedGoal.lean#L704)): $$h(\\varnothing) '
                              '= \\alpha(U) + \\alpha(R \\setminus U)$$, $$h(\\{r\\}) = \\alpha(U \\setminus '
                              'N(r)) + \\alpha(R \\setminus U)$$, hence $$h(\\varnothing) + \\alpha(U '
                              '\\setminus N(r)) = h(\\{r\\}) + \\alpha(U)$$.',
 'EHFPaper.Statement.exchange': 'In an even-hole-free graph, for an independent set $$T \\subseteq N(x)$$ '
                                'containing $$r$$ and $$S = T \\setminus \\{r\\}$$: $$h(T) + h(\\varnothing) '
                                '\\le h(S) + h(\\{r\\})$$.',
 'EHFPaper.Statement.treeExample': 'In the tree with edges $$xr, rd, rp, pq$$, the components of $$G - '
                                   'N[x]$$ are $$\\{p, q\\}$$ and $$\\{d\\}$$; the first has a maximum '
                                   'independent set avoiding $$N(r)$$, the second has none; $$\\alpha(G) = '
                                   '3$$ and $$\\alpha(G - x) = 2$$.',
 'EHFPaper.Statement.coveredEquiv': 'The two forms of "covered" agree.',
 'EHFPaper.Cited.chudnovskySeymour': 'An even-hole-free graph contains no theta, no near-prism and no even '
                                     'wheel. Cited from [Chudnovsky and '
                                     'Seymour](https://doi.org/10.1016/j.jctb.2023.02.009).',
 'EHFPaper.Cited.properWheel': 'If $$G$$ is even-hole-free and $$v$$ is the center of a proper wheel with '
                               'rim $$p$$, then no component $$D$$ of $$G - N[v]$$ has the whole rim inside '
                               '$$N[D]$$. Cited from [Abrishami, Chudnovsky and '
                               'Vušković](https://doi.org/10.1016/j.jctb.2022.05.009), in the form stated by '
                               '[Chudnovsky et al.](https://doi.org/10.1090/tran/9807).',
 'EHFPaper.Statement.chosenHubFree': 'For a pair chosen with $$U(x,r)$$ inclusion-minimal in an '
                                     'even-hole-free graph, $$G[U(x,r)]$$ is hub-free.',
 'EHFPaper.Cited.wagon': 'If the subgraph induced by $$Y$$ has no induced pair of disjoint edges and no '
                         'clique of size $$t + 1$$, then $$Y$$ is the union of at most $$\\binom{t+1}{2}$$ '
                         'independent sets. Cited from '
                         '[Wagon](https://doi.org/10.1016/0095-8956(80)90093-3).',
 'EHFPaper.Statement.rootFamily': 'For each root $$v$$, $$D_v$$ is a component of $$H$$ and $$\\mathcal{P}_v '
                                  '= \\{\\varnothing\\}$$.',
 'EHFPaper.Statement.componentMaximum': 'A maximum independent set consists of a maximum independent set in each '
                                        'component. The values at the roots add up to its size.',
 'EHFPaper.Statement.result': '$$\\alpha(H - A) = \\alpha(H)$$ if and only if $$\\varnothing \\in '
                              '\\mathcal{Q}_v$$ for every root $$v$$.',
 'EHFPaper.Statement.loopInvariant': 'At the beginning of each iteration $$\\alpha(G_0[S]) = \\alpha(G_0)$$: '
                                     'every vertex set reached from $$V(G_0)$$ by rounds of the main loop '
                                     'has the independence number of $$G_0$$.',
 'EHFPaper.Statement.tablesCorrect': 'The tables determine whether some maximum independent set of $$H$$ avoids '
                                     '$$A$$. The answer determines which endpoint the algorithm deletes.',
 'EHFPaper.Statement.stepPreserves': 'Each deletion preserves the independence number of the current graph.',
 'EHFPaper.Statement.loopPostcondition': 'A run of the main loop from $$S$$ is a sequence of rounds that '
                                         'ends with an edgeless graph, and the set left is independent and '
                                         'has $$\\alpha(G_0[S])$$ vertices.',
 'EHFPaper.CostStatement.dataEvents': 'The runs with data (`EvalD`) are the runs with events (`RunT`) with '
                                      'their data added: each erases to a run with events, each run with '
                                      'events has one, and it is unique.',
 'EHFPaper.CostStatement.pairChoice': 'The pair $$(x, r)$$ minimizing $$(\\vert U(x,r) \\vert, x, r)$$ is '
                                      'chosen in $$O(n^4)$$ operations; the procedure reports "no edge" '
                                      'exactly when the current graph has no edge.',
 'EHFPaper.CostStatement.ordering': 'The ordering procedure on $$H = G[U]$$ takes $$O(n^7 + '
                                    'n^{K+2}(n+1)^{2K})$$ operations, whether it succeeds or fails.',
 'EHFPaper.CostStatement.familyVertex': 'When the algorithm processes a new vertex, it updates the family of '
                                        'cliques and removes duplicates. The family has at most $$(n+1)^2$$ members '
                                        'at each stage.',
 'EHFPaper.CostStatement.family': 'The family $$C(J)$$ is constructed in $$O(n^6)$$ operations; the result '
                                  'lists `cliqueFamily G J` without repetition.',
 'EHFPaper.CostStatement.candidateCalls': 'The search examines at most $$(n+1)^{2K}$$ subfamilies of cliques.',
 'EHFPaper.CostStatement.candidateTest': 'For $$n \\ge 1$$, function 28 tests whether every component $$R$$ '
                                         'of $$J-Z$$ has $$\\alpha(B\\cap R)\\le K$$ in at most '
                                         '$$c(n^2+n^{K+1})$$ steps.',
 'EHFPaper.CostStatement.candidateMinimumInvariant': 'The search keeps the lexicographically least sorted list '
                                                     'among the unions that pass the balance test.',
 'EHFPaper.Lang.roundRecompute': 'After deleting a vertex, the algorithm can recompute the components and their '
                                 'neighborhoods in quadratic time.',
 'EHFPaper.CostStatement.forest': 'From an ordering `ord` of the vertices of $$U$$, the sets $$D_v$$ and the '
                                  'children of every vertex are found in $$O(n^3)$$ operations, and the '
                                  'roots in $$O(n^2)$$.',
 'EHFPaper.Statement.keyCount': 'In a stronger form: for $$H = G[U]$$, if $$\\alpha_H(B_v) \\le L$$, then '
                                '$$\\vert \\mathcal{P}_v \\vert \\le \\sum_{j=0}^{\\min(m,L)} \\binom{m}{j} '
                                '\\le (m+1)^L$$ with $$m = \\vert U \\vert$$, which is at most the number of '
                                'vertices of the current graph $$G$$ used in Eq. (10).',
 'EHFPaper.Statement.archive': 'The total number of forbidden sets stored across all vertices is at most '
                               '$$n(n+1)^L$$.',
 'EHFPaper.CostStatementB.edgeGeneration': 'Under the table hypothesis, the first pass along one edge $$vu$$ '
                                           'of the forest (function 213) produces from the family stored at '
                                           '$$v$$ the family of $$u$$, the increasing list of every set '
                                           'obtained at $$u$$ once, in at most $$c\\,(n+1)^L((n+1)((n+1)^L + '
                                           '1))$$ steps in total.',
 'EHFPaper.CostStatement.tablePasses': 'For $$n\\ge 1$$ and an ordering satisfying the bound of Theorem 4.10, the '
                                       'two passes and the test at the roots together take $$O(n^2(n+1)^{2L})$$ '
                                       'steps.',
 'EHFPaper.CostStatement.emptyInput': 'With no vertex the algorithm stops at once with the empty set, after '
                                      'a constant number of operations.',
 'EHFPaper.CostStatement.mainTheorem': 'On an even-hole-free graph with $$n\\ge 1$$ vertices, at most $$n-1$$ '
                                       'deletions and one final edge test give a maximum independent set in '
                                       '$$O(n^3(n+1)^{2L})$$ steps and in $$O(n^3(n+1)^{2L})$$ operations.',
 'EHFPaper.Statement.routesFirstVertices': 'The first vertices of three pairwise disjoint, pairwise '
                                           'anticomplete paths are distinct and pairwise nonadjacent.',
 'EHFPaper.Statement.routesRemark': 'An $$N(a)\\text{-}A$$ path, $$A$$ an atom outside $$N[a]$$, does not '
                                    'contain $$a$$, and its vertices after the first lie in the component of '
                                    '$$J - N[a]$$ that contains $$A$$.',
 'EHFPaper.Statement.namingWConnected': 'Under the hypotheses of Lemma 6.2, for every ordering the graph $$W '
                                        '= H - \\{a, z\\}$$ is connected.',
 'EHFPaper.Statement.armPyramid': 'A $$z$$-arm $$f$$ at the edge $$uv$$ of an $$xy$$-path $$P$$ with no '
                                  'neighbor of $$z$$ gives a pyramid with apex $$a$$ and base $$w, u, v$$; '
                                  'its constituent paths go through $$z$$ and the arm, through $$x$$ to '
                                  '$$u$$, and through $$y$$ to $$v$$.',
 'EHFPaper.Statement.twoOnHole': 'In an even-hole-free graph $$G[J]$$, a vertex outside a hole with exactly '
                                 'two neighbors on the hole has them consecutive.',
 'EHFPaper.Statement.threeOnHole': 'In a hub-free even-hole-free graph, a vertex with at least three '
                                   'neighbors on a hole has exactly three, two of them consecutive.',
 'EHFPaper.Statement.pathHole': 'For every $$xy$$-path $$P$$ in $$W$$, the set $$V(P) \\cup \\{a\\}$$ '
                                'induces a hole $$C(P)$$, and $$P$$ has odd length.',
 'EHFPaper.Statement.pathNeighbors': 'If $$z$$ has a neighbor on an $$xy$$-path $$P$$ in $$W$$, then its '
                                     'neighbors on $$P$$ are exactly two consecutive internal vertices.',
 'EHFPaper.Statement.chosenOrdering': 'Under the hypotheses of Lemma 6.2 the choice rule can be followed, '
                                      'and for every ordering it allows, no $$xy$$-path in $$W$$ contains a '
                                      'neighbor of $$z$$.',
 'EHFPaper.Statement.elementaryReverse': 'The reverse of an elementary change is an elementary change.',
 'EHFPaper.Statement.armSegmentEnd': 'An initial segment `f 0, …, f t` of a path that is a $$z$$-arm on the '
                                     'path $$p$$ ends at the first vertex of the path with a neighbor on '
                                     '$$p$$: `f t` has a neighbor on $$p$$ and no earlier vertex has one.',
 'EHFPaper.Statement.zoneFacts': 'With the ordering of Lemma 6.2, for $$t$$ adjacent to $$z$$ in $$W$$, no '
                                 '$$xy$$-path in $$W$$ contains $$t$$. The set $$T$$ is nonempty and $$U\\cup T$$ is '
                                 'connected and contains $$t$$.',
 'EHFPaper.Statement.routeCutComponents': 'Separating the three pendant vertices amounts to leaving at most one of '
                                          'their distinct attachment vertices in each remaining component.',
 'EHFPaper.Statement.segmentPyramid': 'When more than 16 closed neighborhoods are needed, two distinct legs '
                                      'of a pyramid meet the segment.',
 'EHFPaper.Statement.strongBrambleFacts': 'Two members of a bramble may touch by an edge. In a strong bramble every '
                                          'two members intersect.',
 'EHFPaper.Statement.contactSubpath': 'The first and last neighbors of a vertex on a path determine its contact '
                                      'subpath. Disjoint contact subpaths inherit the order of the path.',
 'EHFPaper.Statement.segmentPyramidFromTerminals': 'If 16 closed neighborhoods do not suffice to cover the specified common neighbors, there exist five such neighbors with well-separated subpaths and a pyramid through three of them whose two outer paths meet the segment.',
 'EHFPaper.Statement.betaComponent': 'For a bramble and a set $$X$$ that does not hit it, the members '
                                     'disjoint from $$X$$ lie in one component $$\\beta(X)$$ of $$J - X$$; '
                                     "and $$\\beta(X') \\subseteq \\beta(X)$$ if $$X \\subseteq X'$$ and "
                                     "$$X'$$ does not hit the bramble either.",
 'EHFPaper.Statement.endpointsSuffice': 'A set that contains at least one end of every $$X\\text{-}A$$ path '
                                        'of $$G[J]$$ meets every such path.',
 'EHFPaper.Statement.conflictSelf': 'Each pair conflicts with itself.',
 'EHFPaper.Statement.boundsAddUp': 'The two bounds of Lemma 6.22 add up to the bound 29 of Lemma 6.21: the '
                                   'union of a set of independence number at most 14 and one of independence '
                                   'number at most 15 has independence number at most 29.',
 'EHFPaper.Cited.motzkinStraus': 'For a nonempty graph and nonnegative reals `x u` with sum one, the sum of '
                                 'the squares plus twice the sum of `x u * x v` over the edges is at least '
                                 '$$1/\\alpha$$. Cited from [Motzkin and '
                                 'Straus](https://doi.org/10.4153/CJM-1965-053-6).',
 'EHFPaper.Cited.atomDecomposition': 'Every nonempty graph has a tree decomposition in which each bag '
                                     'induces an atom and each adhesion is a clique. Cited from '
                                     '[Diestel](https://doi.org/10.1007/978-3-662-70107-2).',
 'EHFPaper.Statement.bagNeighborsClique': 'In a tree decomposition of $$G[H]$$ whose bags induce atoms and '
                                          'whose adhesions are cliques, for every bag $$A$$ the neighbors in '
                                          '$$A$$ of each component of $$H - A$$ form a clique.',
 'EHFPaper.Cited.chordalCliqueTree': 'Every chordal graph has a tree decomposition whose bags are cliques. '
                                     'Cited from [Diestel](https://doi.org/10.1007/978-3-662-70107-2).',
 'EHFPaper.Statement.inZFamilyIff': 'For $$Z \\subseteq D$$, $$Z \\in \\mathcal{Z}$$ iff for every $$Q '
                                    '\\subseteq X$$ with $$\\alpha(Q) \\le 2$$ some member of the bramble is '
                                    'disjoint from $$Z \\cup Q$$; and $$\\mathcal{F}_Z$$ is nonempty for $$Z '
                                    '\\in \\mathcal{Z}$$.',
 'EHFPaper.Statement.traceFamilyMono': "For $$Z' \\subseteq Z$$ every member of $$\\mathcal{F}_Z$$ is a "
                                       "member of $$\\mathcal{F}_{Z'}$$: the trace $$B \\cap X$$ of a member "
                                       'disjoint from the deleted set does not depend on that set.',
 'EHFPaper.Statement.traceBramble': 'For $$Z \\subseteq D$$, a connected set of $$J - a$$ disjoint from '
                                    '$$Z$$ and meeting $$X$$ has a trace on $$X$$ that is connected in '
                                    '$$H_Z$$; and $$\\mathcal{F}_Z$$ is a bramble in $$H_Z$$.',
 'EHFPaper.Statement.globalHitRestated': 'In a hub-free even-hole-free graph $$G[J]$$ every bramble is hit '
                                         'by the union of at most $$K$$ members of $$\\mathcal{C}(J)$$.',
 'EHFPaper.CostStatement.degreeInBounds': 'The degree of the explicit bound is $$2L+3=60449$$. The field '
                                          'describes how the degree depends on the constants, without '
                                          'asserting a bound for an algorithm based on improved lemmas.',
 'EHFPaper.Statement.weightedExchangeFails': 'The deletion rule can fail with vertex weights. On a three-vertex '
                                             'path with weights 1, 10 and 1, deleting the middle vertex lowers the '
                                             'maximum weight from 10 to 2.'}
# By Lean name: what each theorem of comparator.json says that is no result of the paper and has no mark there.
BEYOND = {}
# Optional field tables after the standard index. Each group is (file, Prop structure, proof theorem).
FIELD_GROUPS = (('Statements/PaperMain.lean', 'AllPaperStatements', 'all_paper_statements'),
 ('Statements/CostAll.lean', 'AllCostStatements', 'all_cost_statements'))
FIELD_PREFIX = 'EHFPaper.'
# Full declaration name -> section label, for fields without a passage.
FIELD_UNLOCATED = {'EHFPaper.CostStatement.entryBodies': 'sec:time',
 'EHFPaper.CostStatement.eventCounts': 'sec:time',
 'EHFPaper.CostStatement.programFacts': 'sec:time'}
# Reviewed source and cleveref labels, including equations, figures, sections and items.
FIELD_SHA256 = 'fd574c3bde2d09254e17ce1965e9a38352a8295f7fdb9bc890de7ba43bd7f52a'
FIELD_LABELS = {'sec:intro': ('section', '1'),
 'thm:main': ('theorem', '1.1'),
 'sec:related': ('subsection', '1.2'),
 'sec:overview': ('subsection', '1.3'),
 'fig:overview': ('figure', '1'),
 'ovstep:delete': ('ovstep', '1'),
 'ovstep:edge': ('ovstep', '2'),
 'ovstep:structure': ('ovstep', '3'),
 'ovstep:order': ('ovstep', '4'),
 'ovstep:dp': ('ovstep', '5'),
 'sec:prelim': ('section', '2'),
 'fig:configurations': ('figure', '2'),
 'lem:td-facts': ('lemma', '2.1'),
 'lem:td-facts-a': ('part', 'a'),
 'lem:td-facts-b': ('part', 'b'),
 'lem:td-facts-c': ('part', 'c'),
 'sec:algorithm': ('section', '3'),
 'sec:main-loop': ('subsection', '3.1'),
 'eq:union': ('equation', '1'),
 'step:pair': ('step', '1'),
 'step:order': ('step', '2'),
 'step:decide': ('step', '3'),
 'fig:domain': ('figure', '3'),
 'ex:union': ('example', '3.1'),
 'sec:order': ('subsection', '3.2'),
 'step:pool-add': ('eitem', '2'),
 'eq:constants': ('equation', '2'),
 'eq:balance': ('equation', '3'),
 'sec:tables': ('subsection', '3.3'),
 'eq:children': ('equation', '4'),
 'rem:td': ('remark', '3.2'),
 'eq:projection': ('equation', '5'),
 'sec:correctness': ('section', '4'),
 'sec:deletion': ('subsection', '4.1'),
 'lem:safe': ('lemma', '4.1'),
 'lem:safe-x': ('part', '1'),
 'lem:safe-r': ('part', '2'),
 'eq:cancel': ('equation', '6'),
 'eq:exchange': ('equation', '7'),
 'fig:exchange': ('figure', '4'),
 'sec:covered': ('subsection', '4.2'),
 'lem:host': ('lemma', '4.2'),
 'lem:wheel-parity': ('lemma', '4.3'),
 'lem:wheel': ('lemma', '4.4'),
 'lem:nohub': ('lemma', '4.5'),
 'sec:order-proof': ('subsection', '4.3'),
 'lem:pool': ('lemma', '4.6'),
 'lem:cliquecover': ('lemma', '4.7'),
 'lem:globalhit': ('lemma', '4.8'),
 'lem:balanced': ('lemma', '4.9'),
 'thm:order': ('theorem', '4.10'),
 'sec:tables-proof': ('subsection', '4.4'),
 'lem:projection': ('lemma', '4.11'),
 'lem:score': ('lemma', '4.12'),
 'eq:score': ('equation', '8'),
 'eq:result': ('equation', '9'),
 'sec:correct-proof': ('subsection', '4.5'),
 'prop:correct': ('proposition', '4.13'),
 'sec:time': ('section', '5'),
 'eq:key-count': ('equation', '10'),
 'eq:archive': ('equation', '11'),
 'sec:brambles': ('section', '6'),
 'sec:routes': ('subsection', '6.1'),
 'lem:routes': ('lemma', '6.1'),
 'sec:route-naming': ('subsubsection', '6.1.1'),
 'fig:arms': ('figure', '5'),
 'lem:route-naming': ('lemma', '6.2'),
 'lem:route-naming-b': ('part', 'b'),
 'lem:route-naming-c': ('part', 'c'),
 'lem:connector': ('lemma', '6.3'),
 'lem:connector-a': ('part', 'a'),
 'lem:connector-b': ('part', 'b'),
 'lem:connector-c': ('part', 'c'),
 'lem:route-pyramid': ('lemma', '6.4'),
 'sec:route-changes': ('subsubsection', '6.1.2'),
 'fig:elementary-change': ('figure', '6'),
 'lem:route-changes': ('lemma', '6.5'),
 'lem:route-separated': ('lemma', '6.6'),
 'lem:route-lost': ('lemma', '6.7'),
 'sec:route-missed': ('subsubsection', '6.1.3'),
 'lem:route-switch': ('lemma', '6.8'),
 'lem:route-pair': ('lemma', '6.9'),
 'fig:arm-pair': ('figure', '7'),
 'lem:route-uniform': ('lemma', '6.10'),
 'sec:route-persistence': ('subsubsection', '6.1.4'),
 'lem:route-first': ('lemma', '6.11'),
 'lem:route-loss': ('lemma', '6.12'),
 'lem:route-end': ('lemma', '6.13'),
 'lem:route-double': ('lemma', '6.14'),
 'sec:route-cut': ('subsubsection', '6.1.5'),
 'lem:route-boundary': ('lemma', '6.15'),
 'lem:route-cut': ('lemma', '6.16'),
 'sec:route-proof': ('subsubsection', '6.1.6'),
 'sec:centres': ('subsection', '6.2'),
 'lem:centres': ('lemma', '6.17'),
 'lem:pyramid-separation': ('lemma', '6.18'),
 'lem:five-terminals': ('lemma', '6.19'),
 'lem:segment-separation': ('lemma', '6.20'),
 'sec:local': ('subsection', '6.3'),
 'lem:localhit': ('lemma', '6.21'),
 'lem:endpointcover': ('lemma', '6.22'),
 'lem:atomintercept': ('lemma', '6.23'),
 'sec:local-td': ('subsubsection', '6.3.3'),
 'lem:localsupport': ('lemma', '6.24'),
 'lem:localnesting': ('lemma', '6.25'),
 'sec:combine': ('subsection', '6.4'),
 'sec:conclusion': ('section', '7')}
# End of the settings.
OUTPUT = ROOT / "CORRESPONDENCE.md"
PAPER = ROOT / "paper/paper.tex"
LABELS = ROOT / "scripts/expected_paper_labels.tsv"
BEGIN = "<!-- generated by scripts/gen_correspondence.py: begin -->"
END = "<!-- generated by scripts/gen_correspondence.py: end -->"
MARK = re.compile(r"^[ \t]*% lax begin (\S+)[ \t]*$")
UNMARK = re.compile(r"^[ \t]*% lax end[ \t]*$")
KIND = "(" + "|".join(KINDS) + ")"
# A statement that is printed again later sits in thmtools' restatable: \begin{restatable}[title]{theorem}{name}.
BLOCK = re.compile(r"\\(begin|end)\s*\{(?:" + KIND + r"\}|(restatable)\}(?:\s*(?:\[[^\]]*\])?\s*\{" + KIND
                   + r"\}\s*\{[^{}]*\})?)")
COUNTING = re.compile(r"\\(newtheorem|declaretheorem|newaliascnt|numberwithin|counterwithin|counterwithout)"
                      r"(?![A-Za-z*])")
ARGUMENT = re.compile(r"\s*([\[{])")
# thmtools copies how a shared counter is printed, as \newaliascnt does; \newtheorem without it does not.
THMTOOLS = re.compile(r"\b(?:thmtools|thm-restate)\b")
# Commands after which a counter is counted or printed in a way that the script does not follow; the last two change
# the sections.
UNREAD = re.compile(r"\\(?:(?:set|addto|step|refstep)counter|@addtoreset|counterwith(?:in|out)\*)\s*\{(\w+)\}"
                    r"|\\(?:renewcommand\*?|def|gdef|let)\s*\{?\s*\\the(\w+)"
                    r"|\\end\s*\{appendices\}|\\chapter(?![A-Za-z*])")
HEADING = re.compile(r"\\((?:sub)?section)(?![A-Za-z*])|\\(?:appendix|appendices)(?![A-Za-z])"
                     r"|\\begin\s*\{(?:appendix|appendices)\}")
OPENED = re.compile(r"\\begin\s*\{([^{}]+)\}")
LABEL = re.compile(r"\\label\s*(?:\[[^\]]*\]\s*)?\{([^{}]+)\}")
INPUT = re.compile(r"\\(?:input|include)\s*\{([^{}]+)\}")
# Other commands that read a .tex file: \subfile{file}, \import{folder}{file} and the like.
UNFOLLOWED = re.compile(r"\\(?:subfile(?:include)?|(?:sub)?import|(?:sub)?(?:input|include)from|InputIfFileExists)"
                        r"\s*\{([^{}]*)\}(?:\s*\{([^{}]*)\})?")
HIDDEN = re.compile(r"^[ \t]*\\begin\{comment\}.*?^\\end\{comment\}|\\end\s*\{document\}.*", re.M | re.S)


@dataclass(frozen=True)
class Statement:
    kind: str
    word: str
    number: str
    label: str
    file: str
    first: int
    last: int
    names: tuple
    text: str


@dataclass(frozen=True)
class Passage:
    name: str
    file: str
    first: int
    last: int


def printed_lines(path):
    """The lines of a .tex file without comments, `comment` environments and what follows \\end{document}."""
    # Consume escaped characters in pairs so that \\% still starts a comment.
    text = re.sub(r"\\.|%.*", lambda m: "" if m[0].startswith("%") else m[0], path.read_text(encoding="utf-8"))
    return HIDDEN.sub(lambda m: "\n" * m[0].count("\n"), text).split("\n")


def pieces(path, parents=()):
    """A .tex file and the files it inputs, in the order of the document, as (path, first line, last line)."""
    if not path.is_file() or path in parents:
        raise SystemExit(f"{path.relative_to(ROOT).as_posix()}: missing file, or it inputs itself")
    lines = printed_lines(path)
    start = 0
    for number, line in enumerate(lines, 1):
        for match in UNFOLLOWED.finditer(line):
            given = [name.strip().removesuffix(".tex") for name in (match[1], f"{match[1].strip()}/{match[2]}")]
            if any((ROOT / "paper" / f"{name}.tex").is_file() for name in given):
                raise SystemExit(f"{path.relative_to(ROOT).as_posix()}:{number}: the script follows \\input and "
                                 f"\\include, not {match[0]}")
        for match in INPUT.finditer(line):
            child = ROOT / "paper" / f"{match[1].strip().removesuffix('.tex')}.tex"
            # Any other input is a drawing, a table or a file of the TeX installation, such as glyphtounicode.
            if child.is_file():
                yield path, start, number
                yield from pieces(child, (*parents, path))
                start = number
    yield path, start, len(lines)


def read_marks(path, lines):
    """The passages of one file; a mark that ends belongs to the last one that began."""
    file = path.relative_to(ROOT).as_posix()
    found, stack = [], []
    for number, line in enumerate(lines, 1):
        if match := MARK.match(line):
            stack.append((match[1], number))
        elif UNMARK.match(line):
            if not stack:
                raise SystemExit(f"{file}:{number}: `% lax end` without a beginning")
            name, first = stack.pop()
            found.append(Passage(name, file, first, number))
        elif re.search(r"%\s*lax\b", line):
            raise SystemExit(f"{file}:{number}: cannot read this mark")
    if stack:
        raise SystemExit(f"{file}:{stack[-1][1]}: this mark does not end")
    return sorted(found, key=lambda p: p.first)


def arguments(text, position):
    """The arguments that stand at this position, as (bracket, content)."""
    found = []
    while match := ARGUMENT.match(text, position):
        depth = 0
        for position in range(match.end(), len(text)):
            if not depth and text[position] == {"[": "]", "{": "}"}[match[1]]:
                break
            depth += (text[position] == "{") - (text[position] == "}")
        else:
            break
        found.append((match[1], " ".join(text[match.end():position].split())))
        position += 1
    return found


class Counters:
    """The counters of the sections and statements, stepped and printed as LaTeX does."""

    def __init__(self):
        self.environments = {}  # each environment that the paper declares with a number, and its counter
        self.words = {}  # each of them, and the word that the paper prints for it
        self.alias = {}  # each counter of \newaliascnt, and the one it stands for
        self.copied = set()  # counters that others share by a copy of how they are printed
        self.thmtools = False
        self.within = {"subsection": "section"}  # a counter, and the one that starts it again
        self.values = {}
        self.unread = {}  # a counter that is changed in a way not followed here, and where
        self.body = self.appendix = False

    def read(self, lines, number, where):
        """Take in the declarations and the headings of one line; the arguments may go on in the next lines."""
        line = lines[number - 1]
        self.thmtools = self.thmtools or bool(THMTOOLS.search(line))
        for match in COUNTING.finditer(line):
            if found := arguments("\n".join(lines[number - 1:]), match.end()):
                try:
                    self.declare(match[1], found)
                except (IndexError, ValueError):
                    if COUNTED:
                        raise SystemExit(f"{where}: cannot read this \\{match[1]}; see COUNTED in "
                                         "scripts/gen_correspondence.py") from None
        for match in UNREAD.finditer(line):
            read = match[0] + "}" * (match[0].count("{") - match[0].count("}"))
            self.unread.setdefault(match[1] or match[2] or "section", f"{where} has {read}")
        self.body = self.body or "\\begin{document}" in line
        for match in HEADING.finditer(line) if self.body else ():
            if match[1]:
                self.step(match[1])
            else:
                self.appendix = True
                self.values.update(section=0, subsection=0)

    def declare(self, command, found):
        if any("#" in content for _, content in found[:3]):
            raise ValueError  # the declaration stands inside a macro
        given = [content for bracket, content in found if bracket == "{"]
        if command == "newaliascnt":
            self.alias[given[0]] = given[1]
            self.copied.add(given[1])
        elif command == "newtheorem":
            shared = found[1][1] if found[1][0] == "[" else None
            self.add(given[0], given[1], shared,
                     found[2][1] if not shared and found[2:] and found[2][0] == "[" else None)
            if shared and self.thmtools:
                self.copied.add(shared)
        elif command == "declaretheorem":
            options = found[0][1] if found[0][0] == "[" else ""
            if not re.search(r"(?:^|,)\s*(?:numbered\s*=\s*(?:no|unless)|unnumbered|starred)\b", options):
                shared, outer = (match and match[1] for match in (
                    re.search(rf"(?:^|,)\s*(?:{keys})\s*=\s*\{{?\s*(\w+)", options)
                    for keys in ("sibling|numberlike|sharenumber", "parent|numberwithin|within")))
                word = re.search(r"(?:^|,)\s*(?:name|title|heading)\s*=\s*(?:\{([^{}]*)\}|([^,{}]*))", options)
                for name in given[0].split(","):
                    self.add(name.strip(), (word[1] or word[2] or "") if word else "", shared, outer)
                if shared:
                    self.copied.add(shared)
        else:
            inner, outer = given[:2]
            if found[0][0] == "[" or inner in self.copied or self.resolve(inner) != inner:
                # Printed as letters or in Roman numerals, or no longer as the statements that share this counter.
                raise ValueError
            self.within[inner] = None if command == "counterwithout" else outer

    def add(self, environment, word, shared, outer):
        self.environments[environment] = shared or environment
        self.words[environment] = word.strip()
        if not shared:
            self.within[environment] = outer

    def word(self, environment):
        """What the paper prints before the number, such as Theorem for the environment thm."""
        word = self.words.get(environment, "")
        return word if re.fullmatch(r"[^\W\d_][^\\{}$~|]*", word) else environment.title()

    def resolve(self, counter):
        """The counter that is stepped: an environment or a counter of \\newaliascnt may share that of another one."""
        while (shared := self.alias.get(counter) or self.environments.get(counter, counter)) != counter:
            counter = shared
        return counter

    def outer(self, counter):
        return self.resolve(self.within.get(counter))

    def step(self, counter):
        self.values[counter] = self.values.get(counter, 0) + 1
        self.restart(counter)

    def restart(self, counter):
        for inner in self.within:
            if self.outer(inner) == counter:
                self.values[inner] = 0
                self.restart(inner)

    def shown(self, counter):
        value = self.values.get(counter, 0)
        own = ascii_uppercase[value - 1:value] if self.appendix and counter == "section" else str(value)
        outer = self.outer(counter)
        return f"{self.shown(outer)}.{own}" if outer else own

    def next(self, kind, where):
        """The number that LaTeX prints for a statement that begins here, such as 3.2 or, in an appendix, A.2."""
        counter = name = self.resolve(self.environments.get(kind))
        unread = {self.resolve(other): why for other, why in self.unread.items()}
        while name in {"section", "subsection", *self.environments} - unread.keys():
            name = self.outer(name)
        if name or not counter:
            why = unread.get(name, f"it uses the counter {name}") if name else "no .tex file declares it with a number"
            raise SystemExit(f"{where}: cannot count this {kind}, because {why}; see KINDS and COUNTED in "
                             "scripts/gen_correspondence.py")
        self.step(counter)
        return self.shown(counter)


def statement_text(source, printed, start, stop):
    """What a statement says: its lines without the environment, the title, its own label and the comments."""
    lines = [*printed[:-1], printed[-1][:stop]]
    lines = [lines[0][start:], *(line for line, raw in zip(lines[1:], source[1:]) if line.strip() or not raw.strip())]
    text = "\n".join(lines).strip()
    if text.startswith("["):
        depth = 0
        for i, character in enumerate(text):
            depth += (character == "{") - (character == "}")
            if character == "]" and not depth:  # TeX ends a title at the first ] outside braces.
                text = text[i + 1:]
                break
    return "\n".join(line.rstrip() for line in LABEL.sub("", text, count=1).strip().split("\n"))


def read_paper():
    """The numbered statements and the marked passages, both in the order of the paper."""
    sources, texts, marks, counters = {}, {}, {}, Counters()
    statements, passages = [], []
    for path, start, stop in pieces(PAPER):
        if path not in texts:
            sources[path] = path.read_text(encoding="utf-8").split("\n")
            marks[path] = read_marks(path, sources[path])
            passages += marks[path]
            texts[path] = printed_lines(path)
        file = path.relative_to(ROOT).as_posix()
        current = None
        for number, line in enumerate(texts[path][start:stop], start + 1):
            counters.read(texts[path], number, f"{file}:{number}")
            if unknown := [name for name in OPENED.findall(line) if name in counters.environments.keys() - {*KINDS}]:
                raise SystemExit(f"{file}:{number}: the numbered environment {unknown[0]} is not in KINDS")
            if "restatable*" in OPENED.findall(line):
                raise SystemExit(f"{file}:{number}: the script reads restatable, not restatable*")
            found = sorted([*BLOCK.finditer(line), *LABEL.finditer(line)], key=lambda m: m.start())
            for match in found:
                if match.re is LABEL:
                    # The first label in a statement is its own; equations and list items come after it.
                    if current and not current[2]:
                        current = (*current[:2], match[1], *current[3:])
                    continue
                action, name = match[1], match[2] or match[3]
                if action == "begin":
                    if current:
                        raise SystemExit(f"{file}:{number}: {name} inside an open {current[0]}")
                    if not (kind := match[2] or match[4]):
                        raise SystemExit(f"{file}:{number}: cannot read this restatable")
                    shown = counters.next(kind, f"{file}:{number}") if COUNTED else ""
                    current = (name, number, None, kind, match.end(), shown)
                elif not current or current[0] != name:
                    raise SystemExit(f"{file}:{number}: unexpected end of {name}")
                else:
                    _, first, label, kind, begin, shown = current
                    if not label:
                        raise SystemExit(f"{file}:{first}: {kind} without a label")
                    names = tuple(p.name for p in marks[path] if p.first <= number and p.last >= first)
                    text = statement_text(sources[path][first - 1:number], texts[path][first - 1:number],
                                          begin, match.start())
                    statements.append(Statement(kind, counters.word(kind), shown, label, file, first, number, names,
                                                text))
                    current = None
        if current:
            raise SystemExit(f"{file}:{current[1]}: unclosed {current[0]}")
    keys = [s.label for s in statements]
    if len(set(keys)) != len(keys):
        raise SystemExit("paper/: a statement label occurs twice")
    return statements, passages


def listed(statements):
    """Compare the statements with the independent list; the number and the page of each label."""
    found, previous = {}, 0
    with LABELS.open(encoding="utf-8", newline="") as stream:
        for i, (statement, row) in enumerate(zip_longest(statements, csv.reader(stream, delimiter="\t")), 1):
            where = f"scripts/expected_paper_labels.tsv:{i}"
            if row is None:
                missing = [f"{s.kind}\t{s.number or 'NUMBER'}\t{s.label}\tpage N" for s in statements[i - 1:]]
                raise SystemExit("\n".join([f"{where}: the list ends before these statements; compare each number "
                                            "with the PDF, and give the page:", *missing]))
            actual = [statement.kind, statement.number, statement.label] if statement else None
            given = row[:3] if COUNTED else [*row[:1], "", *row[2:3]]
            if len(row) != 4 or not row[1] or given != actual or not re.fullmatch(r"page [1-9][0-9]*", row[3]):
                raise SystemExit(f"{where}: the paper has {actual}, the list has {row}")
            if int(row[3][5:]) < previous:
                raise SystemExit(f"{where}: {statement.label} on {row[3]} follows page {previous}")
            previous = int(row[3][5:])
            found[statement.label] = row[1], row[3][5:]
    return found


def check_quotations(statements, extra):
    """Each theorem of the challenge quotes its statement, so a change of the paper cannot pass unnoticed.

    One that the paper marks only outside the numbered statements, such as at a footnote, quotes words of this
    passage. HYPOTHESES says for each of these theorems what it takes from published work."""
    for decl in main_results():
        where, doc = f"{decl.file}:{decl.line}", " ".join(decl.doc.split())
        cited = [s for s in statements if decl.name in s.names]
        for s in cited:
            if f"“{' '.join(s.text.split())}”" not in doc:
                raise SystemExit(f"{where}: the docstring does not quote {s.label} as {s.file}, lines "
                                 f"{s.first}–{s.last}, has it now. If the paper has changed, compare the Lean "
                                 "statement with it again; then update the quotation and CORRESPONDENCE.md.")
        passages = [] if cited else [place for *place, names in extra if decl.name in names]
        for file, first, last in passages:
            said = " ".join(" ".join(printed_lines(ROOT / file)[first - 1:last]).split())
            if not any(quotation in said for quotation in re.findall("“([^“”]+)”", doc)):
                raise SystemExit(f"{where}: the docstring quotes no words of {file}, lines {first}–{last}, in “…”")
        if not cited and not passages and decl.name not in BEYOND:
            raise SystemExit(f"{where}: the paper has no mark for {decl.name}; when it is no result of the paper, say "
                             "in BEYOND of scripts/gen_correspondence.py what it states")
        if missing := [key for key in [s.label for s in cited] or [decl.name] if key not in HYPOTHESES]:
            raise SystemExit(f"HYPOTHESES needs an entry for the main result {', '.join(missing)}: the published "
                             'result that its Lean statement takes as a hypothesis, or "None"')


def main_results():
    """The theorems of Challenge.lean, which are those of comparator.json."""
    return [d for d in declarations(ROOT / "Challenge.lean") if d.kind == "theorem"]


def check_notes(names):
    """A name in a note that begins with one of the libraries must exist there. Other names are not checked."""
    roots = {name.partition(".")[0] for name in names}
    for label, note in [*HYPOTHESES.items(), *NOTES.items()]:
        for name in re.findall(r"`([^\W\d][\w'!?]*(?:\.[\w'!?]+)+)`", note):
            if (name.partition(".")[0] in roots and name not in names
                    and not any(other.startswith(f"{name}.") for other in names)):
                raise SystemExit(f"the note for {label} names {name}, which the libraries do not declare")


def marked_names():
    """Every Lean name that the paper marks, and the results beyond the paper, sorted."""
    return sorted({p.name for p in read_paper()[1]} | BEYOND.keys())


def outside(statements, passages):
    """The marked passages that meet no numbered statement, as (file, first line, last line, names)."""
    spans = {}
    for p in passages:
        if not any(s.file == p.file and p.first <= s.last and p.last >= s.first for s in statements):
            # Marks that open on consecutive lines are around one passage.
            key = next((k for k in spans if k[0] == p.file and k[1] <= p.first <= k[2]), (p.file, p.first, p.last))
            spans.setdefault(key, []).append(p.name)
    return [(*key, names) for key, names in spans.items()]


def check_settings(statements, passages, extra):
    """The settings name labels and passages of the paper, and none that needs an entry is missing."""
    labels = {s.label for s in statements}
    unnumbered = {d.name for d in main_results()} - {name for s in statements for name in s.names}
    if unknown := sorted((HYPOTHESES.keys() - unnumbered | NOTES.keys()) - labels):
        raise SystemExit(f"HYPOTHESES and NOTES name labels of no numbered statement: {', '.join(unknown)}")
    if wrong := sorted(BEYOND.keys() - unnumbered | BEYOND.keys() & {p.name for p in passages}):
        raise SystemExit(f"BEYOND names what the paper marks, or no theorem of Challenge.lean: {', '.join(wrong)}")
    texts = [*HYPOTHESES.items(), *NOTES.items(), *PASSAGES.items(), *BEYOND.items()]
    if bars := [key for key, text in texts if "|" in text]:
        raise SystemExit("a | ends a cell of the table; write it in another way, such as \\lvert and \\rvert, in the "
                         f"text for {', '.join(bars)}")
    if breaks := [key for key, text in texts if "\n" in text]:
        raise SystemExit(f"a line break ends the row of the table; write <br> in the text for {', '.join(breaks)}")
    if missing := [s.label for s in statements if not s.names and s.label not in NOTES]:
        raise SystemExit(f"these statements have neither a mark nor a note in NOTES: {', '.join(missing)}")
    if wrong := sorted({names[0] for *_, names in extra} ^ PASSAGES.keys()):
        raise SystemExit("PASSAGES must name the first Lean name of each marked passage outside the numbered "
                         f"statements, and no other: {', '.join(wrong)}")


def render():
    statements, passages = read_paper()
    numbers = listed(statements)
    declared = library_declarations()
    if missing := sorted({p.name for p in passages} - declared.keys()):
        raise SystemExit(f"names marked in paper/ but not declared in the libraries: {', '.join(missing)}")
    extra = outside(statements, passages)
    if missing := sorted(BEYOND.keys() - declared.keys()):
        raise SystemExit(f"names of BEYOND that the libraries do not declare: {', '.join(missing)}")
    check_settings(statements, passages, extra)
    check_quotations(statements, extra)
    check_notes(declared.keys())

    def lines(file, first, last):
        name = "" if file == "paper/paper.tex" else f"{file.removeprefix('paper/')}, "
        return f"[{name}{first}–{last}]({quote(file)}#L{first}-L{last})"

    def lean(names):
        found = [declared[name] for name in dict.fromkeys(names)]
        return ("<br>".join(f"[`{d.name}`]({quote(d.file)}#L{d.line})" for d in found) or "—",
                "<br>".join(f"[{file}]({quote(file)})" for file in dict.fromkeys(d.file for d in found)) or "—")

    unmarked = sum(not s.names for s in statements)
    others = (", and notes say why the others have none" if unmarked > 1 else
              ", and a note says why the other one has none" if unmarked else "")
    output = [
        BEGIN, "", "## Numbered statements", "",
        f"The paper has {len(statements)} numbered statements. Lean declarations are marked at "
        f"{len(statements) - unmarked} of them{others}.", "",
        "| Number | Label | Page | Lines | Verbatim statement | Lean name | File | External hypotheses | Notes |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    quotes, anchors = [], {}
    for s in statements:
        number, page = numbers[s.label]
        title = f"{s.word} {number}"
        # GitHub makes the anchor of a heading in this way.
        anchor = re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-")
        seen = anchors[anchor] = anchors.get(anchor, -1) + 1
        text = f"[Text](#{anchor}{f'-{seen}' if seen else ''})"
        names, files = lean(s.names)
        premise = HYPOTHESES.get(s.label, "None") if s.names else "—"
        output.append(f"| {title} | `{s.label}` | page {page} | {lines(s.file, s.first, s.last)} | {text} | "
                      f"{names} | {files} | {premise} | {NOTES.get(s.label, '—')} |")
        quotes += [f"### {title}", "", "```tex", s.text, "```", ""]
    # Only a main result there has an entry in HYPOTHESES.
    assumed = {name for *_, names in extra for name in names} & HYPOTHESES.keys()
    if extra:
        output += ["", "## Marked passages outside the numbered statements", "",
                   "| Passage | Lines | Lean names | Files |" + " External hypotheses |" * bool(assumed),
                   "| --- | --- | --- | --- |" + " --- |" * bool(assumed)]
    for *place, names in extra:
        premises = "<br>".join(HYPOTHESES.get(name, "—") for name in dict.fromkeys(names))
        output.append(f"| {PASSAGES[names[0]]} | {lines(*place)} | {' | '.join(lean(names))} |"
                      + f" {premises} |" * bool(assumed))
    if BEYOND:
        output += ["", "## Results beyond the paper", "", "These theorems are not statements of the paper.", "",
                   "| Result | Lean name | File | External hypotheses |", "| --- | --- | --- | --- |"]
    for name, text in BEYOND.items():
        output.append(f"| {text} | {' | '.join(lean([name]))} | {HYPOTHESES[name]} |")
    output += ["", "## Verbatim paper statements", "", *quotes, END]
    counts = (f"{len(statements)} statements, {unmarked} of them without a mark, "
              f"{len({p.name for p in passages})} declarations")
    return "\n".join(output), counts, declared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="compare without writing")
    group.add_argument("--names", action="store_true", help="print the Lean names marked in the paper")
    args = parser.parse_args()
    if args.names:
        print("\n".join(marked_names()))
        return
    index, counts, declared = render()
    text = OUTPUT.read_text(encoding="utf-8")
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(BEGIN) > text.index(END):
        raise SystemExit("CORRESPONDENCE.md: expected one pair of markers around the generated index")
    content = text[:text.index(BEGIN)] + index + text[text.index(END) + len(END):]
    if FIELD_GROUPS:
        import field_index
        content = field_index.update(content, declared, FIELD_GROUPS, FIELD_PREFIX,
                                     FIELD_UNLOCATED, FIELD_SHA256, FIELD_LABELS)
        field_index.check_links(content, declared)
    elif "<!-- field index:" in text or FIELD_LABELS or FIELD_UNLOCATED or FIELD_SHA256 or FIELD_PREFIX:
        raise SystemExit("A detailed index needs FIELD_GROUPS")
    if args.check:
        if text != content:
            raise SystemExit("CORRESPONDENCE.md is stale. Run python3 scripts/gen_correspondence.py")
        print(f"CORRESPONDENCE.md is up to date ({counts}).")
    else:
        OUTPUT.write_text(content, encoding="utf-8", newline="\n")
        print(f"Generated the index of CORRESPONDENCE.md ({counts}).")


if __name__ == "__main__":
    main()
