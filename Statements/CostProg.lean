import Statements.CostLang
import Statements.CostProgB
import Statements.CostProgC

/-!
# Operation count of sec:time: the program

The bodies of functions 0-99 of the one program in which the algorithm of the paper is
written, and the program `prog` itself. This file contains syntax only; the modules
`CostUnion`, `CostPick`, `CostPool`, ... prove what each function computes and in how many
steps.
-/

namespace EHFPaper.Lang

/-- Function 0, arguments `xs ys`: the list `xs` followed by `ys`. -/
abbrev appBody : Expr :=
  .caseL 0 (.ret 1) 2 3
    (.letC 4 0 [3, 1] (.letA 5 (.cons 2 4) (.ret 5)))

/-- Function 1, arguments `S x`: the members of `S` other than `x` and not adjacent to `x`. -/
abbrev extBody : Expr :=
  .caseL 0 (.ret 0) 2 3
    (.letC 4 1 [3, 1]
      (.letA 5 (.vEq 2 1)
        (.ifE 5 (.ret 4)
          (.letA 6 (.adj 1 2)
            (.ifE 6 (.ret 4) (.letA 7 (.cons 2 4) (.ret 7)))))))

/-- Function 2, arguments `xs u`: the pair of the members of `xs` adjacent to `u` and of the
members not adjacent to `u`. -/
abbrev splitBody : Expr :=
  .caseL 0 (.letA 2 .nil (.letA 3 (.pair 2 2) (.ret 3))) 2 3
    (.letC 4 2 [3, 1]
      (.letA 5 (.fst 4)
        (.letA 6 (.snd 4)
          (.letA 7 (.adj 1 2)
            (.ifE 7
              (.letA 8 (.cons 2 5) (.letA 9 (.pair 8 6) (.ret 9)))
              (.letA 8 (.cons 2 6) (.letA 9 (.pair 5 8) (.ret 9))))))))

/-- Function 3, arguments `clock fr un re`: the graph search (paper.tex 1749-1750). `fr` holds the
vertices reached and not yet scanned, `un` the vertices not reached, `re` the scanned ones.
One round takes a vertex of `fr`, moves its neighbors in `un` to `fr`, and records it in
`re`, so `re` lists the scanned vertices in reverse order of scanning. The list `clock`
bounds the number of rounds. -/
abbrev searchBody : Expr :=
  .caseL 0 (.ret 3) 4 5
    (.caseL 1 (.ret 3) 6 7
      (.letC 8 2 [2, 6]
        (.letA 9 (.fst 8)
          (.letA 10 (.snd 8)
            (.letC 11 0 [9, 7]
              (.letA 12 (.cons 6 3)
                (.letC 13 3 [5, 11, 10, 12] (.ret 13))))))))

/-- Function 4, arguments `v xs`: is `v` a member of `xs`? -/
abbrev memBody : Expr :=
  .caseL 1 (.letA 2 .ff (.ret 2)) 2 3
    (.letA 4 (.vEq 0 2)
      (.ifE 4 (.ret 4) (.letC 5 4 [0, 3] (.ret 5))))

/-- Function 5, arguments `ext re`: the members of `ext` that occur in `re`, in the order of
`ext`. -/
abbrev keepBody : Expr :=
  .caseL 0 (.ret 0) 2 3
    (.letC 4 5 [3, 1]
      (.letC 5 4 [2, 1]
        (.ifE 5 (.letA 6 (.cons 2 4) (.ret 6)) (.ret 4))))

/-- Function 6, arguments `S x r`: Eq. (1), paper.tex 826-828: U(x,r) in the graph induced by
the list `S`, as a sublist of `S`. The paper (paper.tex 850, 1749-1751) finds all components of
`G - N[x]` and keeps those that meet `N(r)`; this function instead makes one graph search
(function 3) in `S - N[x]` started from all neighbors of `r` there, so it scans only the
vertices of U(x,r). The resulting set is the same. Function 5 restores the order of `S`. -/
abbrev unionBody : Expr :=
  .letC 3 1 [0, 1]
    (.letC 4 2 [3, 2]
      (.letA 5 (.fst 4)
        (.letA 6 (.snd 4)
          (.letA 7 .nil
            (.letC 8 3 [3, 5, 6, 7]
              (.letC 9 5 [3, 8] (.ret 9)))))))

/-- Function 7, arguments `xs ys`: is `xs` shorter than `ys`? Both lists are walked together,
so no integer is needed. -/
abbrev shorterBody : Expr :=
  .caseL 1 (.letA 2 .ff (.ret 2)) 2 3
    (.caseL 0 (.letA 4 .tt (.ret 4)) 4 5 (.letC 6 7 [5, 3] (.ret 6)))

/-- Function 8, arguments `S x best rs`: step (1) of the main loop for the pairs `(x, r)` with
`r` in `rs` (paper.tex 1738-1751). `best` is empty or holds one triple `(U, (x', r'))`. If `x`
and `r` are adjacent, U(x,r) is computed and the triple is replaced when U(x,r) is shorter
than the stored set. -/
abbrev pickInnerBody : Expr :=
  .caseL 3 (.ret 2) 4 5
    (.letA 6 (.adj 1 4)
      (.ifE 6
        (.letC 7 6 [0, 1, 4]
          (.caseL 2
            (.letA 8 (.pair 1 4) (.letA 9 (.pair 7 8) (.letA 10 .nil (.letA 11 (.cons 9 10)
              (.letC 12 8 [0, 1, 11, 5] (.ret 12))))))
            8 9
            (.letA 10 (.fst 8)
              (.letC 11 7 [7, 10]
                (.ifE 11
                  (.letA 12 (.pair 1 4) (.letA 13 (.pair 7 12) (.letA 14 .nil
                    (.letA 15 (.cons 13 14) (.letC 16 8 [0, 1, 15, 5] (.ret 16))))))
                  (.letC 12 8 [0, 1, 2, 5] (.ret 12)))))))
        (.letC 7 8 [0, 1, 2, 5] (.ret 7))))

/-- Function 9, arguments `S best xs`: function 8 for every `x` in `xs`. -/
abbrev pickOuterBody : Expr :=
  .caseL 2 (.ret 1) 3 4
    (.letC 5 8 [0, 3, 1, 0] (.letC 6 9 [0, 5, 4] (.ret 6)))

/-- Function 10, argument `S`: step (1) of the main loop (paper.tex 838-840, 1735-1755). On `S`
listed in the fixed order without repetition, it returns the empty list when the graph induced
by `S` has no edge, and otherwise the one-member list of the pair `(x, r)` that minimizes
(|U(x,r)|, x, r) (`pick_spec`). -/
abbrev pickBody : Expr :=
  .letA 1 .nil
    (.letC 2 9 [0, 1, 0]
      (.caseL 2 (.ret 2) 3 4
        (.letA 5 (.snd 3) (.letA 6 .nil (.letA 7 (.cons 5 6) (.ret 7))))))

/-- Function 11, arguments `v C`: is `v` adjacent to every member of `C`? -/
abbrev allAdjBody : Expr :=
  .caseL 1 (.letA 2 .tt (.ret 2)) 2 3
    (.letA 4 (.adj 0 2) (.ifE 4 (.letC 5 11 [0, 3] (.ret 5)) (.ret 4)))

/-- Function 12, arguments `v F`: rule (1) of paper.tex 930: every member `C` of the family `F`
becomes `v :: C` when `v` is complete to `C` and stays unchanged otherwise. -/
abbrev growAllBody : Expr :=
  .caseL 1 (.ret 1) 2 3
    (.letC 4 12 [0, 3]
      (.letC 5 11 [0, 2]
        (.ifE 5 (.letA 6 (.cons 0 2) (.letA 7 (.cons 6 4) (.ret 7)))
          (.letA 6 (.cons 2 4) (.ret 6)))))

/-- Function 13, arguments `v u ys`: the members of `ys` adjacent to both `v` and `u`. -/
abbrev commonBody : Expr :=
  .caseL 2 (.ret 2) 3 4
    (.letC 5 13 [0, 1, 4]
      (.letA 6 (.adj 0 3)
        (.ifE 6
          (.letA 7 (.adj 1 3) (.ifE 7 (.letA 8 (.cons 3 5) (.ret 8)) (.ret 5)))
          (.ret 5))))

/-- Function 14, arguments `v us ys`: rule (2) of paper.tex 931-932: for every `u` in `us` not
adjacent to `v`, the set `v` followed by the common neighbors of `u` and `v` in `ys`. -/
abbrev seedsBody : Expr :=
  .caseL 1 (.ret 1) 3 4
    (.letC 5 14 [0, 4, 2]
      (.letA 6 (.adj 0 3)
        (.ifE 6 (.ret 5)
          (.letC 7 13 [0, 3, 2] (.letA 8 (.cons 0 7) (.letA 9 (.cons 8 5) (.ret 9)))))))

/-- Function 15, arguments `xs ys`: are the two lists of vertices equal? (paper.tex 1785,
comparing two sets.) -/
abbrev eqListBody : Expr :=
  .caseL 0
    (.caseL 1 (.letA 2 .tt (.ret 2)) 2 3 (.letA 4 .ff (.ret 4)))
    2 3
    (.caseL 1 (.letA 4 .ff (.ret 4)) 4 5
      (.letA 6 (.vEq 2 4) (.ifE 6 (.letC 7 15 [3, 5] (.ret 7)) (.ret 6))))

/-- Function 16, arguments `l F`: does the list `l` occur in the family `F`? -/
abbrev memListBody : Expr :=
  .caseL 1 (.letA 2 .ff (.ret 2)) 2 3
    (.letC 4 15 [0, 2] (.ifE 4 (.ret 4) (.letC 5 16 [0, 3] (.ret 5))))

/-- Function 17, arguments `cands acc`: rule (3) of paper.tex 933: every member of `cands` that
does not occur in `acc` yet is put in front of `acc`. -/
abbrev insertAllBody : Expr :=
  .caseL 0 (.ret 1) 2 3
    (.letC 4 16 [2, 1]
      (.ifE 4 (.letC 5 17 [3, 1] (.ret 5))
        (.letA 5 (.cons 2 1) (.letC 6 17 [3, 5] (.ret 6)))))

/-- Function 18, arguments `v ys F`: processing the vertex `v` after the vertices `ys`
(paper.tex 928-934): the empty set, the sets of rule (1) and the sets of rule (2), one copy of
each. -/
abbrev poolStepBody : Expr :=
  .letC 3 12 [0, 2]
    (.letC 4 14 [0, 1, 1]
      (.letA 5 .nil
        (.letA 6 (.cons 5 5)
          (.letC 7 17 [3, 6] (.letC 8 17 [4, 7] (.ret 8))))))

/-- Function 19, argument `J`: the family of paper.tex 925-935 for the list `J`, the last
member processed first (for `J` in the fixed order, this is the paper's decreasing order of
labels). -/
abbrev famBody : Expr :=
  .caseL 0 (.letA 1 .nil (.letA 2 (.cons 1 1) (.ret 2))) 1 2
    (.letC 3 19 [2] (.letC 4 18 [1, 2, 3] (.ret 4)))

/-- Function 20, arguments `clock fr un re`: the graph search of function 3, returning the
pair of the scanned vertices and the vertices not reached. -/
abbrev searchPBody : Expr :=
  .caseL 0 (.letA 4 (.pair 3 2) (.ret 4)) 4 5
    (.caseL 1 (.letA 6 (.pair 3 2) (.ret 6)) 6 7
      (.letC 8 2 [2, 6]
        (.letA 9 (.fst 8)
          (.letA 10 (.snd 8)
            (.letC 11 0 [9, 7]
              (.letA 12 (.cons 6 3)
                (.letC 13 20 [5, 11, 10, 12] (.ret 13))))))))

/-- Function 21, arguments `clock rem`: the components of the graph induced by the list `rem`
(paper.tex 1803): one graph search from the first vertex not reached yet, repeated on the
vertices not reached. The list `clock` bounds the number of components. The components come
in order of their first vertex in `rem`, but each component is listed in reverse order of the
search, not in the fixed order of paper.tex 1725 (for a single edge and `rem = [0, 1]` the
result is `[[1, 0]]`). The last member of each list is thus the first vertex of the component
in `rem`; functions 202 and 204 read it. Functions 27 and 303 use each list only as a set. -/
abbrev compsBody : Expr :=
  .caseL 0 (.ret 0) 2 3
    (.caseL 1 (.ret 1) 4 5
      (.letA 6 .nil
        (.letA 7 (.cons 4 6)
          (.letC 8 20 [1, 7, 5, 6]
            (.letA 9 (.fst 8)
              (.letA 10 (.snd 8)
                (.letC 11 21 [3, 10] (.letA 12 (.cons 9 11) (.ret 12)))))))))

/-- Function 22, arguments `a ch`: is `a` adjacent to no member of `ch`? -/
abbrev antiBody : Expr :=
  .caseL 1 (.letA 2 .tt (.ret 2)) 2 3
    (.letA 4 (.adj 0 2)
      (.ifE 4 (.letA 5 .ff (.ret 5)) (.letC 5 22 [0, 3] (.ret 5))))

/-- Function 23, arguments `cl xs ch`: paper.tex 956 and 1808-1811: is there an independent set
with as many vertices as the list `cl` has links, chosen from `xs` and with no neighbor in
`ch`? Each vertex of `xs` is taken or skipped; the search stops when enough vertices are
chosen or `xs` is exhausted. The paper examines every `(K+1)`-subset of `B - Z`; function 27
instead calls this search on `B ∩ R` for one component `R` at a time, the search never extends
a choice by a vertex adjacent to a chosen one, and it stops at the first success.
`CostStatement.subsetStep` bounds one extension step and the whole search tree. -/
abbrev hasIndepBody : Expr :=
  .caseL 0 (.letA 3 .tt (.ret 3)) 3 4
    (.caseL 1 (.letA 5 .ff (.ret 5)) 5 6
      (.letC 7 22 [5, 2]
        (.ifE 7
          (.letA 8 (.cons 5 2)
            (.letC 9 23 [4, 6, 8]
              (.ifE 9 (.ret 9) (.letC 10 23 [0, 6, 2] (.ret 10)))))
          (.letC 8 23 [0, 6, 2] (.ret 8)))))

/-- The steps that put `j` more links in front of the list in variable 0. -/
def unitsGo : ℕ → Expr
  | 0 => .ret 0
  | j + 1 => .letA 0 (.cons 1 0) (unitsGo j)

/-- A function without arguments that returns a list of `k` links. The constants K = 10074 and
K+1 = 10075 enter the program only as such lists (functions 24 and 25; paper.tex 955-956),
never as integers. -/
def unitsBody (k : ℕ) : Expr := .letA 1 .nil (.letA 0 .nil (unitsGo k))

/-- Function 26, arguments `xs zs`: the members of `xs` that do not occur in `zs`. -/
abbrev keepNotBody : Expr :=
  .caseL 0 (.ret 0) 2 3
    (.letC 4 26 [3, 1]
      (.letC 5 4 [2, 1]
        (.ifE 5 (.ret 4) (.letA 6 (.cons 2 4) (.ret 6)))))

/-- Function 27, arguments `comps B kcl`: Eq. (3), paper.tex 949-957: does no component in the
list `comps` contain an independent set of `B` with as many vertices as `kcl` has links? For
each component it takes the members that lie in `B` (function 5) and runs function 23 on them;
it stops at the first component that contains such a set. The paper (paper.tex 1805-1809)
instead records the component of each vertex and tests every `(K+1)`-subset of `B - Z`; both
decide Eq. (3). -/
abbrev balCompsBody : Expr :=
  .caseL 0 (.letA 3 .tt (.ret 3)) 3 4
    (.letC 5 5 [3, 1]
      (.letA 6 .nil
        (.letC 7 23 [2, 5, 6]
          (.ifE 7 (.letA 8 .ff (.ret 8)) (.letC 8 27 [4, 1, 2] (.ret 8))))))

/-- Function 28, arguments `J B Z kcl`: the test of one candidate `Z` (paper.tex 956,
1803-1811): the components of `J - Z` and the test of function 27. -/
abbrev passesBody : Expr :=
  .letC 4 26 [0, 2] (.letC 5 21 [4, 4] (.letC 6 27 [5, 1, 3] (.ret 6)))

/-- Function 29, arguments `v Cs`: does `v` occur in one of the lists of `Cs`? -/
abbrev memAnyBody : Expr :=
  .caseL 1 (.letA 2 .ff (.ret 2)) 2 3
    (.letC 4 4 [0, 2] (.ifE 4 (.ret 4) (.letC 5 29 [0, 3] (.ret 5))))

/-- Function 30, arguments `J Cs`: the union of the lists of `Cs` as a sublist of `J`
(paper.tex 1803, forming the union `Z`). -/
abbrev unionOfBody : Expr :=
  .caseL 0 (.ret 0) 2 3
    (.letC 4 30 [3, 1]
      (.letC 5 29 [2, 1]
        (.ifE 5 (.letA 6 (.cons 2 4) (.ret 6)) (.ret 4))))

/-- Function 31, arguments `xs ys`: is `xs` lexicographically less than `ys`, a proper prefix
first (paper.tex 957, 1819-1820)? -/
abbrev lexLtBody : Expr :=
  .caseL 1 (.letA 2 .ff (.ret 2)) 2 3
    (.caseL 0 (.letA 4 .tt (.ret 4)) 4 5
      (.letA 6 (.vLt 4 2)
        (.ifE 6 (.ret 6)
          (.letA 7 (.vLt 2 4)
            (.ifE 7 (.letA 8 .ff (.ret 8)) (.letC 8 31 [5, 3] (.ret 8)))))))

/-- Function 32, arguments `kcl F`: a list with as many links as the shorter of the two
lists (paper.tex 955: `min(K, |C(J)|)`). -/
abbrev minClockBody : Expr :=
  .caseL 0 (.ret 0) 2 3
    (.caseL 1 (.ret 1) 4 5
      (.letC 6 32 [3, 5] (.letA 7 .nil (.letA 8 (.cons 7 6) (.ret 8)))))

/-- Function 34, arguments `chosen J B kcl1 best`: one candidate of the search (paper.tex
955-957, 1803-1820): form the union `Z` of the chosen members, test Eq. (3), and keep `Z` if
it passes and is lexicographically less than the best union so far. `best` is empty or holds
one list. -/
abbrev evalCandBody : Expr :=
  .letC 5 30 [1, 0]
    (.letC 6 28 [1, 2, 5, 3]
      (.ifE 6
        (.caseL 4 (.letA 7 .nil (.letA 8 (.cons 5 7) (.ret 8))) 7 8
          (.letC 9 31 [5, 7]
            (.ifE 9 (.letA 10 .nil (.letA 11 (.cons 5 10) (.ret 11))) (.ret 4))))
        (.ret 4)))

/-- Function 33, arguments `cl F chosen J B kcl1 best`: the subfamilies of `F` with exactly
`|cl|` further members (paper.tex 955, 1797): each member of `F` is taken or skipped; a
complete choice is passed to function 34; a choice that cannot be completed is dropped. -/
abbrev enumSubBody : Expr :=
  .caseL 0 (.letC 7 34 [2, 3, 4, 5, 6] (.ret 7)) 7 8
    (.caseL 1 (.ret 6) 9 10
      (.letA 11 (.cons 9 2)
        (.letC 12 33 [8, 10, 11, 3, 4, 5, 6]
          (.letC 13 33 [0, 10, 2, 3, 4, 5, 12] (.ret 13)))))

/-- Function 35, arguments `J B`: the search for a balanced separator (paper.tex 955-958,
1797-1820): the family of function 19, the two lists of K and K+1 links, and the enumeration
of function 33. The result is empty when the search fails and holds the chosen union
otherwise. -/
abbrev sepSearchBody : Expr :=
  .letC 2 19 [0]
    (.letC 3 24 []
      (.letC 4 25 []
        (.letC 5 32 [3, 2]
          (.letA 6 .nil
            (.letC 7 33 [5, 2, 6, 0, 1, 4, 6] (.ret 7))))))

/-- Function 60, arguments `clock S`: the main loop of Sec. 3.1 (paper.tex 835-847) over the
list `S` of the remaining vertices. Each round calls function 310 (one iteration) on `S`: an
empty result means that `G[S]` has no edge, and the loop returns the one-member list of `S`;
a one-member result holds the list of the vertices that remain after the deletion, and the
loop continues with it; any longer result means that the ordering procedure failed, and the
loop returns the empty list. The list `clock` bounds the number of rounds; when it is used
up, the loop returns the one-member list of `S`. -/
abbrev mainBody : Expr :=
  .caseL 0 (.letA 2 .nil (.letA 3 (.cons 1 2) (.ret 3))) 2 3
    (.letC 4 310 [1]
      (.caseL 4 (.letA 5 .nil (.letA 6 (.cons 1 5) (.ret 6))) 5 6
        (.caseL 6 (.letC 7 60 [3, 5] (.ret 7)) 7 8 (.letA 9 .nil (.ret 9)))))

/-- Function 61, argument `S`: the algorithm on the list `S` of all vertices in the fixed
order: the main loop with `S` itself as the clock (at most `|S| - 1` deletions and one final
test). -/
abbrev algBody : Expr :=
  .letC 1 60 [0, 0] (.ret 1)

/-- Functions 0-99 of the program: the bodies 0-35, 60 and 61; every other number below 100
returns at once. -/
def progA : Prog
  | 0 => appBody
  | 1 => extBody
  | 2 => splitBody
  | 3 => searchBody
  | 4 => memBody
  | 5 => keepBody
  | 6 => unionBody
  | 7 => shorterBody
  | 8 => pickInnerBody
  | 9 => pickOuterBody
  | 10 => pickBody
  | 11 => allAdjBody
  | 12 => growAllBody
  | 13 => commonBody
  | 14 => seedsBody
  | 15 => eqListBody
  | 16 => memListBody
  | 17 => insertAllBody
  | 18 => poolStepBody
  | 19 => famBody
  | 20 => searchPBody
  | 21 => compsBody
  | 22 => antiBody
  | 23 => hasIndepBody
  | 24 => unitsBody 10074
  | 25 => unitsBody 10075
  | 26 => keepNotBody
  | 27 => balCompsBody
  | 28 => passesBody
  | 29 => memAnyBody
  | 30 => unionOfBody
  | 31 => lexLtBody
  | 32 => minClockBody
  | 33 => enumSubBody
  | 34 => evalCandBody
  | 35 => sepSearchBody
  | 60 => mainBody
  | 61 => algBody
  | _ => .ret 0

/-- The program of the algorithm: functions 0-99 from `progA`, 100-299 from `progB`
(`CostProgB`), 300 and above from `progC` (`CostProgC`). It is one fixed finite table of
function bodies (`prog_finite` in `CostFinite`). -/
def prog : Prog := fun i =>
  bif i.blt 100 then progA i else bif i.blt 300 then progB i else progC i

/-- A list of lists of vertices as a value. -/
def encLL {ι : Type} {n : ℕ} : List (List ι) → Val ι n
  | [] => .nil
  | l :: t => .cons (encL l) (encLL t)

/-- A list of links without content as a value. -/
def encU {ι : Type} {n : ℕ} : List Unit → Val ι n
  | [] => .nil
  | _ :: t => .cons .nil (encU t)

/-- An optional list of vertices as a value: the empty list, or the one-member list of it. -/
def encO {ι : Type} {n : ℕ} : Option (List ι) → Val ι n
  | none => .nil
  | some Z => .cons (encL Z) .nil

end EHFPaper.Lang
