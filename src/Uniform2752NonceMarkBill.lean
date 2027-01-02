import Uniform2752NonceMarkTest
import Uniform2752ReaderBill
import Uniform2752ReaderPanels

/-! NonceMarkCapacity2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)


open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2752 (images2752)
open ReaderService
namespace ReaderLeaf
variable (p : ReaderLeaf) (pg : Programs images2752.sizes)
    (a : ShrincsGolf.Adversary images2752.sizes) (q : ℕ)
    (g : Game Answer) (u : ReaderAtom q)

open ReaderService.MarkCapacity
abbrev DeskKey := IndexAt images2752.sizes
abbrev Target (L : Type) := L → Uniform2754.Menu.Answer → Prop

variable (r : DeskKey → Fin 14) (T : Target DeskKey)

def assign : ReaderLeaf := {p with desk := MarkCapacity.install p.desk r T}

abbrev stream := (p.paidTag pg a q).launches u.2.2 ((p.paidTag pg a q).cleanCore g u)

def eligibleAnswer := Edge p.desk r (p.stream pg a q g u) u.2.2

theorem fee_independent (U : Target DeskKey) :
    ((p.assign r T).paidTag pg a q).rateSum g u =
      ((p.assign r U).paidTag pg a q).rateSum g u := by
  unfold ServiceTag.rateSum
  apply sum_congr rfl
  intro j _
  exact congrArg Outer.Joint.ExtMeter.ActionRate.fee
    (tick_rate p.desk r T (p.stream pg a q g u) u.2.2 U (Suffix.idx j))

theorem mark_iff (fit : Admissible r T) :
    ((p.assign r T).paidTag pg a q).marked g u ↔
      signal g ((p.paidTag pg a q).terminalCore g u) ∨
      ∃ k w, p.eligibleAnswer pg a q g u r k w ∧ T k w :=
  or_congr Iff.rfl (suffix_iff p.desk r T (p.stream pg a q g u) u.2.2 fit)

#print axioms fee_independent
#print axioms mark_iff
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
