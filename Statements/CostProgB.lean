import Statements.CostLang

/-!
# Operation count of sec:time: the program, functions 100 and above

The bodies of the functions for the forest and the tables (paper.tex 1836-1910). Syntax only.
`CostProg` imports this file: the one program of the algorithm is the finite table
`prog i = if i < 100 then progA i else if i < 300 then progB i else progC i`, where `progA`
(functions 0-99) is in `CostProg` and `progC` (functions 300 and above) in `CostProgC`. Bodies
defined here may call other functions by their numbers (the docstring of each body gives its
number); `CostProg` must not be imported here.
-/

namespace EHFPaper.Lang

/-- Function 200, argument `C`: the last member of the list `C`, as a list with at most one
member. -/
abbrev lastBody : Expr :=
  .caseL 0 (.ret 0) 1 2
    (.caseL 2 (.letA 3 .nil (.letA 4 (.cons 1 3) (.ret 4))) 3 4
      (.letC 5 200 [2] (.ret 5)))

/-- Function 201, argument `Cs`: the last members of the lists of `Cs`. -/
abbrev lastsBody : Expr :=
  .caseL 0 (.ret 0) 1 2
    (.letC 3 201 [2]
      (.letC 4 200 [1]
        (.caseL 4 (.ret 3) 5 6 (.letA 7 (.cons 5 3) (.ret 7)))))

/-- Function 202, arguments `U suf`: for the first vertex `v` of the list `suf = v_i, …, v_s`,
the triple of `v`, the set `D_v` in the order of the list `U`, and the children of `v`
(paper.tex 999-1000, 1005-1006, 1836). The children are listed in the order of `suf`, the order in
which function 21 finds their components, not in the fixed order. -/
abbrev nodeBody : Expr :=
  .caseL 1 (.ret 1) 2 3
    (.letA 4 .nil
      (.letA 5 (.cons 2 4)
        (.letC 6 20 [1, 5, 3, 4]
          (.letA 7 (.fst 6)
            (.letC 8 5 [0, 7]
              (.letC 9 5 [3, 7]
                (.letC 10 21 [9, 9]
                  (.letC 11 201 [10]
                    (.letA 12 (.pair 8 11)
                      (.letA 13 (.pair 2 12) (.ret 13)))))))))))

/-- Function 203, arguments `U suf`: the triples of function 202 for all vertices of the list
`suf`, in its order. -/
abbrev forestBody : Expr :=
  .caseL 1 (.ret 1) 2 3
    (.letC 4 202 [0, 1] (.letC 5 203 [0, 3] (.letA 6 (.cons 4 5) (.ret 6))))

/-- Function 204, argument `ord`: the roots of the forest (paper.tex 1005): the first vertices
of the components of the graph induced by the list `ord`, listed in the order of `ord`. -/
abbrev rootsBody : Expr :=
  .letC 1 21 [0, 0] (.letC 2 201 [1] (.ret 2))

/-- Function 210, arguments `T v d`: the second component of the first pair of the list `T`
whose first component is the vertex `v`; `d` when there is none (paper.tex 1884: locating the
table of a vertex). -/
abbrev assocBody : Expr :=
  .caseL 0 (.ret 2) 3 4
    (.letA 5 (.fst 3)
      (.letA 6 (.vEq 1 5)
        (.ifE 6 (.letA 7 (.snd 3) (.ret 7)) (.letC 7 210 [4, 1, 2] (.ret 7)))))

/-- Function 291, arguments `K rows`: one search in a table (paper.tex 1877-1886): the entry of
the first row whose list equals `K` (compared by function 15), as a list with at most one member.
For the increasing lists (`sortSet`) stored in the tables, list equality is set equality. -/
abbrev lookBody : Expr :=
  .caseL 1 (.ret 1) 2 3
    (.letA 4 (.fst 2)
      (.letC 5 15 [0, 4]
        (.ifE 5 (.letA 6 (.snd 2) (.letA 7 .nil (.letA 8 (.cons 6 7) (.ret 8))))
          (.letC 6 291 [0, 3] (.ret 6)))))

/-- Function 222, arguments `x K`: the list `K` without its leading members that are less
than `x` in the fixed order. -/
abbrev dropLtBody : Expr :=
  .caseL 1 (.ret 1) 2 3
    (.letA 4 (.vLt 2 0) (.ifE 4 (.letC 5 222 [0, 3] (.ret 5)) (.ret 1)))

/-- The end of function 211 for a vertex that is not in `K`: it is kept when the flag is set
and it is adjacent to `v`. -/
abbrev projNo : Expr :=
  .ifE 3 (.letA 11 (.adj 2 4) (.ifE 11 (.letA 12 (.cons 4 7) (.ret 12)) (.ret 7))) (.ret 7)

/-- Function 211, arguments `D K v e`: Eq. (5), paper.tex 1063-1066 and 1877: the members of the
increasing list `D` that occur in the increasing list `K` or, when the flag `e` is set, are
adjacent to `v`. The two lists are merged: for each member `x` of `D` the members of `K` less
than `x` are dropped (function 222) and `x` is compared with the next one. -/
abbrev projBody : Expr :=
  .caseL 0 (.ret 0) 4 5
    (.letC 6 222 [4, 1]
      (.letC 7 211 [5, 6, 2, 3]
        (.caseL 6 projNo 8 9
          (.letA 10 (.vEq 4 8) (.ifE 10 (.letA 11 (.cons 4 7) (.ret 11)) projNo)))))

/-- Function 212, arguments `c acc`: the list `c` is put in front of the family `acc` unless
it occurs there (paper.tex 1883: no repetition). -/
abbrev insBody : Expr :=
  .letC 2 16 [0, 1] (.ifE 2 (.ret 1) (.letA 3 (.cons 0 1) (.ret 3)))

/-- Function 213, arguments `D v Ks acc`: the generation procedure along one forest edge
(paper.tex 1068-1070, 1867-1883): for every set `K` of `Ks`, the set of function 211 without the
flag and, when `v` is not in `K`, the set with the flag, are added to `acc`. -/
abbrev genKidBody : Expr :=
  .caseL 2 (.ret 3) 4 5
    (.letA 6 .ff
      (.letC 7 211 [0, 4, 1, 6]
        (.letC 8 212 [7, 3]
          (.letC 9 4 [1, 4]
            (.ifE 9 (.letC 10 213 [0, 1, 5, 8] (.ret 10))
              (.letA 10 .tt
                (.letC 11 211 [0, 4, 1, 10]
                  (.letC 12 212 [11, 8] (.letC 13 213 [0, 1, 5, 12] (.ret 13))))))))))

/-- Function 214, arguments `F v Ks kids T`: function 213 for every child of `v`; the family
of each child is put in front of the list `T` of families. -/
abbrev genNodeBody : Expr :=
  .caseL 3 (.ret 4) 5 6
    (.letA 7 .nil
      (.letA 8 (.pair 7 7)
        (.letC 9 210 [0, 5, 8]
          (.letA 10 (.fst 9)
            (.letC 11 213 [10, 1, 2, 7]
              (.letA 12 (.pair 5 11)
                (.letA 13 (.cons 12 4) (.letC 14 214 [0, 1, 2, 6, 13] (.ret 14)))))))))

/-- Function 215, arguments `F nodes T`: the first pass (paper.tex 1068-1070, 1899): function 214
for the vertices of the list `nodes` in its order. -/
abbrev forwardBody : Expr :=
  .caseL 1 (.ret 2) 3 4
    (.letA 5 (.fst 3)
      (.letA 6 (.snd 3)
        (.letA 7 (.snd 6)
          (.letA 8 .nil
            (.letC 9 210 [2, 5, 8]
              (.letC 10 214 [0, 5, 9, 7, 2] (.letC 11 215 [0, 4, 10] (.ret 11))))))))

/-- Function 216, argument `rs`: the families of the roots: the empty set only. -/
abbrev initBody : Expr :=
  .caseL 0 (.ret 0) 1 2
    (.letC 3 216 [2]
      (.letA 4 .nil
        (.letA 5 (.cons 4 4) (.letA 6 (.pair 1 5) (.letA 7 (.cons 6 3) (.ret 7))))))

/-- Function 217, arguments `F VT v K e kids`: the sum of the scores of the children of `v` at
the sets of function 211, and whether all their flags are set (paper.tex 1076, 1628-1630). -/
abbrev sumKidsBody : Expr :=
  .caseL 5 (.letA 6 .zero (.letA 7 .tt (.letA 8 (.pair 6 7) (.ret 8)))) 6 7
    (.letC 8 217 [0, 1, 2, 3, 4, 7]
      (.letA 9 .nil
        (.letA 10 (.pair 9 9)
          (.letC 11 210 [0, 6, 10]
            (.letA 12 (.fst 11)
              (.letC 13 211 [12, 3, 2, 4]
                (.letC 14 210 [1, 6, 9]
                  (.letC 15 291 [13, 14]
                    (.letA 16 (.fst 8)
                      (.letA 17 (.snd 8)
                        (.caseL 15 (.letA 18 .ff (.letA 19 (.pair 16 18) (.ret 19))) 18 19
                          (.letA 20 (.fst 18)
                            (.letA 21 (.snd 18)
                              (.letA 22 (.add 20 16)
                                (.ifE 21 (.letA 23 (.pair 22 17) (.ret 23))
                                  (.letA 23 .ff
                                    (.letA 24 (.pair 22 23) (.ret 24))))))))))))))))))

/-- The end of function 218: with the score `s0` and flag `f0` of the choice without `v` in
the variables 16 and 17, and those of the choice with `v` in 13 and 18, the larger score and
the flag of a choice that attains it. -/
abbrev entryCont : Expr :=
  .letA 19 (.nLt 16 13)
    (.ifE 19 (.letA 20 (.pair 13 18) (.ret 20))
      (.letA 20 (.nEq 16 13)
        (.ifE 20
          (.ifE 17 (.letA 21 (.pair 16 17) (.ret 21)) (.letA 21 (.pair 16 18) (.ret 21)))
          (.letA 21 (.pair 16 17) (.ret 21)))))

/-- Function 218, arguments `F VT A v K kids`: the table entry at `v` for the set `K`
(paper.tex 1076-1077): score and flag. -/
abbrev entryBody : Expr :=
  .letA 6 .ff
    (.letC 7 217 [0, 1, 3, 4, 6, 5]
      (.letC 8 4 [3, 4]
        (.ifE 8 (.ret 7)
          (.letA 9 .tt
            (.letC 10 217 [0, 1, 3, 4, 9, 5]
              (.letA 11 .one
                (.letA 12 (.fst 10)
                  (.letA 13 (.add 11 12)
                    (.letA 14 (.snd 10)
                      (.letC 15 4 [3, 2]
                        (.letA 16 (.fst 7)
                          (.letA 17 (.snd 7)
                            (.ifE 15 (.letA 18 .ff entryCont)
                              (.letA 18 (.var 14) entryCont))))))))))))))

/-- Function 219, arguments `F VT A v kids Ks`: the rows of the table at `v`: one entry for
every set of `Ks`. -/
abbrev rowsForBody : Expr :=
  .caseL 5 (.ret 5) 6 7
    (.letC 8 219 [0, 1, 2, 3, 4, 7]
      (.letC 9 218 [0, 1, 2, 3, 6, 4] (.letA 10 (.pair 6 9) (.letA 11 (.cons 10 8) (.ret 11)))))

/-- Function 220, arguments `F T A nodes`: the second pass (paper.tex 1080): the tables of the
vertices of the list `nodes`, the last one first. -/
abbrev backwardBody : Expr :=
  .caseL 3 (.ret 3) 4 5
    (.letC 6 220 [0, 1, 2, 5]
      (.letA 7 (.fst 4)
        (.letA 8 (.snd 4)
          (.letA 9 (.snd 8)
            (.letA 10 .nil
              (.letC 11 210 [1, 7, 10]
                (.letC 12 219 [0, 6, 2, 7, 9, 11]
                  (.letA 13 (.pair 7 12) (.letA 14 (.cons 13 6) (.ret 14))))))))))

/-- Function 221, arguments `VT rs`: the test of Eq. (9), paper.tex 1086: is the flag of the
empty set set at every vertex of `rs`? -/
abbrev answerBody : Expr :=
  .caseL 1 (.letA 2 .tt (.ret 2)) 2 3
    (.letC 4 221 [0, 3]
      (.letA 5 .nil
        (.letC 6 210 [0, 2, 5]
          (.letC 7 291 [5, 6]
            (.caseL 7 (.letA 8 .ff (.ret 8)) 8 9
              (.letA 10 (.snd 8) (.ifE 10 (.ret 4) (.letA 11 .ff (.ret 11)))))))))

/-- Function 290, arguments `U A ord`: the dynamic program (paper.tex 1068-1086, 1899-1910): the
forest, the first pass, the second pass and the test at the roots. -/
abbrev tablesBody : Expr :=
  .letC 3 203 [0, 2]
    (.letC 4 204 [2]
      (.letC 5 216 [4]
        (.letC 6 215 [3, 3, 5] (.letC 7 220 [3, 6, 1, 3] (.letC 8 221 [7, 4] (.ret 8))))))

/-- The functions numbered 100 to 299: 200-204 (the forest), 210-222, 290, 291 (the tables). -/
def progB : Prog
  | 200 => lastBody
  | 201 => lastsBody
  | 202 => nodeBody
  | 203 => forestBody
  | 204 => rootsBody
  | 210 => assocBody
  | 211 => projBody
  | 212 => insBody
  | 213 => genKidBody
  | 214 => genNodeBody
  | 215 => forwardBody
  | 216 => initBody
  | 217 => sumKidsBody
  | 218 => entryBody
  | 219 => rowsForBody
  | 220 => backwardBody
  | 221 => answerBody
  | 222 => dropLtBody
  | 290 => tablesBody
  | 291 => lookBody
  | _ => .ret 0

end EHFPaper.Lang
