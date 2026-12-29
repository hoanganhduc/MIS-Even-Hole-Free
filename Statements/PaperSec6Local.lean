import Statements.PaperWheel
import Statements.PaperOrder
import Statements.PaperSec6Pyramid
import Statements.PaperSec6Sep
import Statements.PaperSec6Pair
import Statements.PaperSec6SwitchMain
import Statements.PaperSec6PairA

/-!
# Local forms of the theta and near-prism exclusions, and their consequences

`localThetaFree`, `localNearPrismFree`: an even-hole-free induced subgraph contains no theta
and no near-prism, from `Wheel.no_theta` and `Wheel.no_nearPrism` of `PaperWheel` (whole
graph) through the restricted graph `restrictTo G J` of `PaperOrder`. With them the
conditional theorems of `PaperSec6Pyramid`, `PaperSec6Sep`, `PaperSec6SwitchMain`,
`PaperSec6Pair` and `PaperSec6PairA` lose their hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EHFPaper

open EHFInterfaces EHFExchange EHFMinimumEdge EHFAvoidance

namespace Sec6

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (J : Finset V)

/-- An induced path of `G[J]` is an induced path of the restricted graph. -/
theorem onPath_toRestrict {p : ℕ → V} {n : ℕ} (path : OnPath G J p n) :
    OnPath (restrictTo G J) J p n :=
  ⟨path.1, fun i j ij jn =>
    ⟨(path.2 i j ij jn).1,
      (adj_in G J (path.1 i (by omega)) (path.1 j jn)).trans (path.2 i j ij jn).2⟩⟩

/-- A route of `G[J]` as a route of the restricted graph: same length, same vertices. -/
def routeToRestrict {x y : V} (P : Route G J x y) : Route (restrictTo G J) J x y :=
  ⟨P.n, P.p, onPath_toRestrict G J P.path, P.first, P.last⟩

end

/-- An even-hole-free induced subgraph `G[J]` contains no theta. -/
theorem localThetaFree : LocalThetaFree := by
  intro V _ _ G _ J free s t theta
  obtain ⟨P, long, apart⟩ := theta
  refine Wheel.no_theta (G := restrictTo G J) (J := J) (restrict_ehf G J free) (s := s) (t := t)
    ⟨fun i => routeToRestrict G J (P i), long, ?_⟩
  intro i j ne k l k0 kn l0 ln
  have h := apart i j ne k l k0 kn l0 ln
  exact ⟨h.1, fun ad => h.2 ((restrict_adj G J).mp ad).1⟩

/-- An even-hole-free induced subgraph `G[J]` contains no near-prism. -/
theorem localNearPrismFree : LocalNearPrismFree := by
  intro V _ _ G _ J free a b prism
  obtain ⟨P, paths, most⟩ := prism
  refine Wheel.no_nearPrism (G := restrictTo G J) (J := J) (restrict_ehf G J free)
    (a := a) (b := b) ⟨fun i => routeToRestrict G J (P i), ?_, most⟩
  intro i j ne k hk l hl
  have hk' : k ≤ (P i).n := hk
  have hl' : l ≤ (P j).n := hl
  have h := paths i j ne k hk l hl
  refine ⟨h.1, ?_⟩
  exact (adj_in G J ((P i).path.1 k (by omega)) ((P j).path.1 l (by omega))).trans h.2

end Sec6

open Sec6

/-- lem:route-pyramid, paper.tex 2086-2090. -/
theorem routePyramid_holds : Statement.routePyramid := routePyramid_of localThetaFree

/-- lem:route-separated, paper.tex 2274-2278. -/
theorem routeSeparated_holds : Statement.routeSeparated := routeSeparated_of localNearPrismFree

/-- lem:route-switch, paper.tex 2329-2332. -/
theorem routeSwitch_holds : Statement.routeSwitch := routeSwitch_of localThetaFree

/-- lem:route-pair, paper.tex 2371-2377. -/
theorem routePair_holds : Statement.routePair := by
  intro V _ _ G _ H a x y z hyp ord
  exact ⟨routePairA_of localThetaFree G H a x y z hyp ord,
    routePairB_of routeSeparated_holds G H a x y z hyp ord⟩

end EHFPaper
