import Uniform2754PairedHighJoin
import Uniform2754PairedHighMediumRun
import Uniform2754PairedHighMenu
namespace Alias29.PairLite.Tape.P2M
open P2 P2Kernel.M
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 500000

def hits (g : Wide) (z : ℕ) := (List.range 51).all (fun k =>
  (List.range 3).all (fun f => decide (g f k = read z f k)))
theorem exactCache {g : Wide} {z : ℕ} (h : hits g z = true) : cache g z = g := by
  funext f k
  unfold cache
  split
  · rename_i p
    have e := List.all_eq_true.mp h k (List.mem_range.mpr p.2)
    exact (of_decide_eq_true (List.all_eq_true.mp e f (List.mem_range.mpr p.1))).symm
  exact rfl

theorem terminalHit : hits P2Kernel.M.g11 P2Kernel.M.z11 = true := by decide +kernel
theorem terminalExact (A : Cells) : P2Kernel.M.w11 = wideRoll A 16 50 0 := by
  rw [P2Kernel.M.w11,exactCache terminalHit,P2Kernel.M.g11,memoEq,fastFinishEq]
  rfl
end Alias29.PairLite.Tape.P2M
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
open Contacts Paired _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2M
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 550000
def z1 (u : ℕ) := if u = 16 then Tape.P2Kernel.M.zU16 else if u = 32 then Tape.P2Kernel.M.zU32 else Tape.P2Kernel.M.zU64
def g1 (u : ℕ) := Tape.broad registered u 1 50 (Tape.expand (Tape.wideRoll registered 16 50 9))
def boundary (u : ℕ) :=
  let B := Tape.expand (Tape.P2Kernel.M.cache (g1 u) (z1 u))
  let x := fun f k => Tape.P2.fastCharge registered u 0 B false f k 0
  _root_.Alias29.FastRows.acc (fun k => _root_.Alias29.PairLite.choose 50 k * ((u-1)^(50-k) *
    max (x 0 k) (x 1 k))) 51

theorem boundaryEq (u : ℕ) (h : hits (g1 u) (z1 u) = true) : boundary u = widePrice u 50 := by
  simp only [boundary,exactCache h,Tape.P2.fastEq]
  rfl

theorem width16 : boundary 16 ≤ price 0 50 * 16^50 := by decide +kernel
theorem width32 : boundary 32 ≤ price 1 50 * 32^50 := by decide +kernel
theorem width64 : boundary 64 ≤ price 2 50 * 64^50 := by decide +kernel

def MediumMiddle := ∀ k : Fin 3, hits (g1 (Event.width k)) (z1 (Event.width k)) = true
theorem finalMedium (h : MediumMiddle) : MediumChecks := by
  intro k
  rw [← boundaryEq _ (h k)]
  fin_cases k
  · exact width16
  · exact width32
  · exact width64
#print axioms finalMedium
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
