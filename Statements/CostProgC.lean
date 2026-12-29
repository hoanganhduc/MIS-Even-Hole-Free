import Statements.CostLang

/-!
# Operation count of sec:time: the program, functions 300-399

The bodies of the functions for the ordering procedure (paper.tex 960-986, 1766-1828). Syntax
only. `CostProg` imports this file: the one program of the algorithm is `prog`, which takes
functions 0-99 from `progA` (`CostProg`), 100-299 from `progB` (`CostProgB`) and 300 and above
from `progC` (this file). Bodies defined here may call functions below 300 by their numbers (the
docstring of each body gives its number); `CostProg` must not be imported here. Every body must
have a number below 400 (`prog_finite` in `CostFinite`).

Functions used from below 300: 0 (append), 2 (split by adjacency), 4 (member), 5 (keep the
members that occur in a list), 6 (the union `U(x,r)`), 10 (choice of the pair), 21
(components), 26 (keep the members that do not occur in a list), 35 (separator search), 290
(the tables).
-/

namespace EHFPaper.Lang

/-- Function 300, arguments `v D`: is `v` adjacent to some member of `D`? -/
abbrev anyAdjBody : Expr :=
  .caseL 1 (.letA 2 .ff (.ret 2)) 2 3
    (.letA 4 (.adj 0 2) (.ifE 4 (.ret 4) (.letC 5 300 [0, 3] (.ret 5))))

/-- Function 301, arguments `U D`: paper.tex 960: the list of `N_H(D)`: the members of `U` that
do not occur in `D` and are adjacent to some member of `D`, in the order of `U`. -/
abbrev rimBody : Expr :=
  .caseL 0 (.ret 0) 2 3
    (.letC 4 301 [3, 1]
      (.letC 5 4 [2, 1]
        (.ifE 5 (.ret 4)
          (.letC 6 300 [2, 1]
            (.ifE 6 (.letA 7 (.cons 2 4) (.ret 7)) (.ret 4))))))

/-- Function 302, arguments `U D`: paper.tex 960-970: the new set `T` for the component `D`.
With `B = N_H(D)`, the search (function 35) is applied to `H[D ∪ B]` and `B`. The result is
the empty list when the search fails, and otherwise the one-member list of `D ∩ Z`, or of the
first member of `D` when `D ∩ Z` is empty. -/
abbrev blockBody : Expr :=
  .letC 2 301 [0, 1]
    (.letC 3 0 [1, 2]
      (.letC 4 5 [0, 3]
        (.letC 5 35 [4, 2]
          (.caseL 5 (.ret 5) 6 7
            (.letC 8 5 [1, 6]
              (.caseL 8
                (.caseL 1 (.letA 9 (.cons 8 8) (.ret 9)) 9 10
                  (.letA 11 (.cons 9 8) (.letA 12 (.cons 11 8) (.ret 12))))
                9 10
                (.letA 11 .nil (.letA 12 (.cons 8 11) (.ret 12)))))))))

/-- Function 303, arguments `ref comps`: every list of `comps` is replaced by the members of
`ref` that occur in it, in the order of `ref` (paper.tex 1725: sets are listed in the fixed
order). -/
abbrev sortEachBody : Expr :=
  .caseL 1 (.ret 1) 2 3
    (.letC 4 303 [0, 3] (.letC 5 5 [0, 2] (.letA 6 (.cons 5 4) (.ret 6))))

/-- Function 304, arguments `comps T rest`: paper.tex 984: the pairs `(C', T)` for the lists
`C'` of `comps`, followed by the list `rest` of pairs. -/
abbrev pairAllBody : Expr :=
  .caseL 0 (.ret 2) 3 4
    (.letC 5 304 [4, 1, 2] (.letA 6 (.pair 3 1) (.letA 7 (.cons 6 5) (.ret 7))))

/-- Function 305, arguments `clock U C T v rest`: paper.tex 983-985: the vertex `v` is appended;
the first pair is replaced by the pairs `(C', T)` for the components `C'` of `H[C \ {v}]` in
order of least label, and the procedure continues (function 306). The result is the empty
list on failure and the one-member list of the ordering otherwise. -/
abbrev advBody : Expr :=
  .letA 6 .nil
    (.letA 7 (.cons 4 6)
      (.letC 8 26 [2, 7]
        (.letC 9 21 [8, 8]
          (.letC 10 303 [8, 9]
            (.letC 11 304 [10, 3, 5]
              (.letC 12 306 [0, 1, 11]
                (.caseL 12 (.ret 12) 13 14
                  (.letA 15 (.cons 4 13) (.letA 16 (.cons 15 6) (.ret 16))))))))))

/-- Function 306, arguments `clock U q`: paper.tex 974-986: the rounds of the ordering procedure
on the list `q` of pairs `(C, T)`. A round takes the first pair; if `C ∩ T` is empty it asks
function 302 for a new set `T` and fails when there is none; then it appends the first member
of `C ∩ T` (function 305). The list `clock` bounds the number of rounds. The result is the
empty list on failure and the one-member list of the ordering otherwise. -/
abbrev orderBody : Expr :=
  .caseL 2 (.letA 3 (.cons 2 2) (.ret 3)) 3 4
    (.caseL 0 (.ret 0) 5 6
      (.letA 7 (.fst 3)
        (.letA 8 (.snd 3)
          (.letC 9 5 [7, 8]
            (.caseL 9
              (.letC 10 302 [1, 7]
                (.caseL 10 (.ret 10) 11 12
                  (.letC 13 5 [7, 11]
                    (.caseL 13 (.ret 13) 14 15
                      (.letC 16 305 [6, 1, 7, 11, 14, 4] (.ret 16))))))
              10 11
              (.letC 12 305 [6, 1, 7, 8, 10, 4] (.ret 12)))))))

/-- Function 307, argument `U`: paper.tex 974-986: the ordering procedure on `H = G[U]`, started
with the components of `H` in order of least label, each paired with the empty set. -/
abbrev procBody : Expr :=
  .letC 1 21 [0, 0]
    (.letC 2 303 [0, 1]
      (.letA 3 .nil
        (.letC 4 304 [2, 3, 3]
          (.letC 5 306 [0, 0, 4] (.ret 5)))))

/-- Function 310, argument `S`: paper.tex 835-847: one iteration of the main loop on the list
`S` of the remaining vertices. The result is the empty list when `G[S]` has no edge. Otherwise
the pair `(x, r)` is chosen (function 10), `U = U(x,r)` is computed (function 6) and ordered
(function 307); with `A = U ∩ N(r)` (function 2) the tables decide (function 290) whether `x`
or `r` is deleted, and the result is the one-member list of the list of the remaining
vertices (function 26). If the ordering procedure fails, the result is a list of two empty
lists. -/
abbrev iterBody : Expr :=
  .letC 1 10 [0]
    (.caseL 1 (.ret 1) 2 3
      (.letA 4 (.fst 2)
        (.letA 5 (.snd 2)
          (.letC 6 6 [0, 4, 5]
            (.letC 7 307 [6]
              (.caseL 7
                (.letA 8 .nil (.letA 9 (.cons 8 8) (.letA 10 (.cons 8 9) (.ret 10))))
                8 9
                (.letC 10 2 [6, 5]
                  (.letA 11 (.fst 10)
                    (.letC 12 290 [6, 11, 8]
                      (.letA 13 .nil
                        (.ifE 12
                          (.letA 14 (.cons 4 13)
                            (.letC 15 26 [0, 14] (.letA 16 (.cons 15 13) (.ret 16))))
                          (.letA 14 (.cons 5 13)
                            (.letC 15 26 [0, 14]
                              (.letA 16 (.cons 15 13) (.ret 16)))))))))))))))

/-- The functions numbered 300-399. -/
def progC : Prog
  | 300 => anyAdjBody
  | 301 => rimBody
  | 302 => blockBody
  | 303 => sortEachBody
  | 304 => pairAllBody
  | 305 => advBody
  | 306 => orderBody
  | 307 => procBody
  | 310 => iterBody
  | _ => .ret 0

end EHFPaper.Lang
