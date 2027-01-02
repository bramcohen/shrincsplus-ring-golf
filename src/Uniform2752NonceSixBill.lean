import Uniform2752NonceSixBalance
import Uniform2752ReaderBill
import Uniform2752ReaderPanels

/-! NonceSixBill2752. -/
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

def sixLeaf : ReaderLeaf := {p with desk := SixBids.shrink p.desk}

abbrev paidTag := p.physical.tag pg a q

theorem sixTerminal :
    (p.sixLeaf.paidTag pg a q).terminalCore g u =
      (p.paidTag pg a q).terminalCore g u := rfl

theorem sixComparison (h : Priced p.desk.quote) :
    let s := p.paidTag pg a q
    let t := p.sixLeaf.paidTag pg a q
    s.rateSum g u ≤ t.rateSum g u ∧ (s.marked g u ↔ t.marked g u) := by
  let s := p.paidTag pg a q
  let v := s.launches u.2.2 (s.cleanCore g u)
  have cmp := SixBids.suffix_ok padding v Desk.labels u.2.2 (SixBids.seed h)
  exact ⟨cmp.1, or_congr Iff.rfl cmp.2⟩

theorem sixCharge (h : Priced p.desk.quote) {η : Prop} {r : ℚ}
    (flag : η → (p.paidTag pg a q).marked g u)
    (cost : r ≤ (p.paidTag pg a q).rateSum g u) :
    castQ (4*floorQ + (r + ind η)) ≤ castQ (4*floorQ) + (p.sixLeaf.paidTag pg a q).bill g u := by
  have cmp := p.sixComparison pg a q g u h
  exact (p.sixLeaf.paidTag pg a q).charge_bill g u (fun e => cmp.2.mp (flag e)) (cost.trans cmp.1)

#print axioms sixTerminal
#print axioms sixComparison
#print axioms sixCharge
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
