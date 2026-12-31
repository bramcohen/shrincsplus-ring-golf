import Uniform2754TransportBottomDriverOuterPhysicalOutputs
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer
namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
namespace Expense
variable {I : Type} [Fintype I] (μ : Law I) {q : ℕ}
open Stopped
open _root_.Alias29.Shortage (Ans)
variable {K : Type}
structure Slots (K I : Type) (q : ℕ) where
 finalAt : Fin q → I → Option K
 middle : Fin q → I → Option K
 input : Fin q → I → Ans
 target : Fin q → I → Target
 read : Fin q → I → Ans
 exclusive : ∀ t i k, finalAt t i = some k → middle t i = none
 first : ∀ t u i k, finalAt t i = some k → finalAt u i = some k → t = u
namespace Slots
variable (s : Slots K I q)
end Slots
open _root_.Alias29.Shortage (Ans)
variable {K : Type}
namespace Slots
variable (s : Slots K I q) (r : Fin q → I → Ans → I)
structure Predicts : Prop where
 last : ∀ a t i y, a ≤ t → s.finalAt a (r t i y) = s.finalAt a i
 middle : ∀ a t i y, a < t → s.middle a (r t i y) = s.middle a i
 input : ∀ a t i y, a < t → s.input a (r t i y) = s.input a i
 goal : ∀ a t i y, a ≤ t → s.target a (r t i y) = s.target a i
 before : ∀ a t i y, a < t → s.read a (r t i y) = s.read a i
 now : ∀ t i y, s.read t (r t i y) = y
variable (p : s.Predicts r)
include p
end Slots
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
