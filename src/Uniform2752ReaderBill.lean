import Uniform2752ReaderAtoms
import Uniform2752ReaderPopulation

/-! A charge on a usable copy uses one signal-or-mark indicator. Its
fee can be any lower bound for the sum of the actual timed suffix fees. -/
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)

private theorem ind_pay {P H : Prop} [Decidable H] (h : P → H) :
    castQ (ind P) ≤ if H then 1 else 0 := by
  by_cases hp : P
  · simp [castQ, ind, hp, h hp]
  · simp [castQ, ind, hp]

namespace ServiceTag
variable {q : ℕ} (s : ServiceTag q) (g : Game Answer) (u : ReaderAtom q)

def terminalCore := (erun (config g) u.1 u.2.1 (s.player u.2.2) q (2^40) emptyCore).1

def cleanCore := {s.terminalCore g u with otherBad := false}

def marked : Prop := signal g (s.terminalCore g u) ∨ s.suffixHit u.2.2 (s.cleanCore g u)

def rateSum : ℚ := ∑ j : Fin (q-4),
  (s.tick u.2.2 (s.cleanCore g u) (Suffix.idx j)).rate.fee

theorem charge_bill {η : Prop} {t : ℚ} (flag : η → s.marked g u)
    (cost : t ≤ s.rateSum g u) :
    castQ (4*floorQ + (t + ind η)) ≤ castQ (4*floorQ) + s.bill g u := by
  have fee : castQ t ≤ s.suffixFee u.2.2 (s.cleanCore g u) :=
    (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr cost)).trans
      (cast_sum_le (fun j : Fin (q-4) =>
        (s.tick u.2.2 (s.cleanCore g u) (Suffix.idx j)).rate.fee) univ)
  rw [add_comm t]
  unfold marked at flag
  exact (castQ_subadd _ _).trans (add_le_add le_rfl
    ((castQ_subadd _ _).trans (add_le_add (ind_pay flag) fee)))

end ServiceTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
