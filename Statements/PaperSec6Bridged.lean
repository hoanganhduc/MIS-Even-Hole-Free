import Statements.PaperS6bEnc
import Statements.PaperS6bAgree
import Statements.PaperS6bRes
import Statements.PaperS6bLocalA
import Statements.PaperS6bCentres
import Statements.PaperS6bLocalB
import Statements.PaperS6bNaming
import Statements.PaperS6bZone
import Statements.PaperS6bTransA
import Statements.PaperS6bTransB
import Statements.PaperS6bChanges

/-!
# Section 6 statements that have an OrderedGoal counterpart, in the paper's form

Each `Statement.<prop>` of `PaperSec6` listed here is proved from its whole-graph form `Global.<prop>`
(proved from OrderedGoal and the hub-free bridges of `PaperBridge`) and the transfer through the graph
restricted to the vertex set. The statements proved directly in the imported modules are
listed at the end of this file.
-/

namespace EHFPaper

/-- `Statement.routes` (paper's form). -/
theorem routes_holds : Statement.routes := routes_transfer routes_global

/-- `Statement.routeNaming` (paper's form). -/
theorem routeNaming_holds : Statement.routeNaming := routeNaming_transfer routeNaming_global

/-- `Statement.pathHole` (paper's form). -/
theorem pathHole_holds : Statement.pathHole := pathHole_transfer pathHole_global

/-- `Statement.pathNeighbors` (paper's form). -/
theorem pathNeighbors_holds : Statement.pathNeighbors := pathNeighbors_transfer pathNeighbors_global

/-- `Statement.routeChanges` (paper's form). -/
theorem routeChanges_holds : Statement.routeChanges := routeChanges_transfer routeChanges_global

/-- `Statement.routeLost` (paper's form). -/
theorem routeLost_holds : Statement.routeLost := routeLost_transfer routeLost_global

/-- `Statement.routeUniform` (paper's form). -/
theorem routeUniform_holds : Statement.routeUniform := routeUniform_transfer routeUniform_global

/-- `Statement.routeFirst` (paper's form). -/
theorem routeFirst_holds : Statement.routeFirst := routeFirst_transfer routeFirst_global

/-- `Statement.routeLoss` (paper's form). -/
theorem routeLoss_holds : Statement.routeLoss := routeLoss_transfer routeLoss_global

/-- `Statement.routeEnd` (paper's form). -/
theorem routeEnd_holds : Statement.routeEnd := routeEnd_transfer routeEnd_global

/-- `Statement.routeDouble` (paper's form). -/
theorem routeDouble_holds : Statement.routeDouble := routeDouble_transfer routeDouble_global

/-- `Statement.zoneFacts` (paper's form). -/
theorem zoneFacts_holds : Statement.zoneFacts := zoneFacts_transfer zoneFacts_global

/-- `Statement.routeBoundary` (paper's form). -/
theorem routeBoundary_holds : Statement.routeBoundary := routeBoundary_transfer routeBoundary_global

/-- `Statement.routeCut` (paper's form). -/
theorem routeCut_holds : Statement.routeCut := routeCut_transfer routeCut_global

/-- `Statement.centres` (paper's form). -/
theorem centres_holds : Statement.centres := centres_transfer centres_global

/-- `Statement.pyramidSeparation` (paper's form). -/
theorem pyramidSeparation_holds : Statement.pyramidSeparation := pyramidSeparation_transfer pyramidSeparation_global

/-- `Statement.fiveTerminals` (paper's form). -/
theorem fiveTerminals_holds : Statement.fiveTerminals := fiveTerminals_transfer fiveTerminals_global

/-- `Statement.segmentSeparation` (paper's form). -/
theorem segmentSeparation_holds : Statement.segmentSeparation := segmentSeparation_transfer segmentSeparation_global

/-- `Statement.localhit` (paper's form). -/
theorem localhit_holds : Statement.localhit := localhit_transfer localhit_global

/-- `Statement.endpointcover` (paper's form). -/
theorem endpointcover_holds : Statement.endpointcover := endpointcover_transfer endpointcover_global

/-- `Statement.atomintercept` (paper's form). -/
theorem atomintercept_holds : Statement.atomintercept := atomintercept_transfer atomintercept_global

/-- `Statement.localsupport` (paper's form). -/
theorem localsupport_holds : Statement.localsupport := localsupport_transfer localsupport_global

/-- `Statement.localnesting` (paper's form). -/
theorem localnesting_holds : Statement.localnesting := localnesting_transfer localnesting_global

/-! Proved directly in the imported modules: `routesRemark_holds`, `namingWConnected_holds`, `threeOnHole_holds`, `elementaryReverse_holds`, `routeCutComponents_holds`, `betaComponent_holds`, `inZFamilyIff_holds`, `traceBramble_holds`. -/

end EHFPaper
