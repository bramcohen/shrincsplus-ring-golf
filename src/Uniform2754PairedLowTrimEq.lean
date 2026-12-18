import Uniform2754PairedLowTrim
import Uniform2754PairedLowCompactEq
namespace Alias29.PairLite.Tape.P1.Compact
open FastRows
set_option maxHeartbeats 3000000
theorem trimHighEq (T : Data) (q b : ℕ) (B : Rates) (f k d : ℕ) :
    trimHigh T q b B f k d = highPay T q b B f k d := by
  simp only [trimHigh,highPay,canonEq,sixEq,simpleEq,nr,stride]
theorem trimStageEq (T : Data) (q D b : ℕ) (B : Rates) :
    trimStage T q D b B = stage T q D b B := by
  have hi : trimHigh T q b B = highPay T q b B :=
    funext fun _ => funext fun _ => funext fun _ => trimHighEq _ _ _ _ _ _ _
  simp only [trimStage,stage,hi,trimmedEq]
theorem trimLe {T : Data} {q D b Q DD : ℕ} {B : Rates}
    (v : Verified b Q DD T) (hq : q ≤ Q) (hd : D ≤ DD)
    (h : b≠10 → Bounded B q) :
    Below (step registered 16 b q D B) (trimStage T q D b B) := by
  rw [trimStageEq]
  exact stageLe v hq hd h
#print axioms trimLe
end Alias29.PairLite.Tape.P1.Compact
