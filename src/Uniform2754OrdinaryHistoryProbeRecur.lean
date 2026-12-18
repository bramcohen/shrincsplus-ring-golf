import Uniform2754OrdinaryHistoryProbeAdjust
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)
def pivotCharge (n : ℕ) :=
  (n+1:ℚ) * avg (fun a : Ticket => if probe k j r a q then
    G a * corrected k j r G (T.filter fun p => ¬probe k j r a p) q n else 0)

theorem pivotEnclosure (h : ∀ a,0 ≤ G a) (n : ℕ) (hn : n<28) (hq : q ∈ T) :
    weightedSweep k j r G (n+1) T ≤ pivotCharge k j r G T q n ∧
    pivotCharge k j r G T q n ≤ 10001/10000 * weightedSweep k j r G (n+1) T := by
  rw [pivotExact k j r G T q n hq,pivotCharge]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply avgMono
    intro a
    split
    · exact mul_le_mul_of_nonneg_left (shareCompare k j r G _ q h n hn).1 (h a)
    exact le_rfl
  rw [mul_left_comm _ (n+1:ℚ),←avgTimes (10001/10000)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avgMono
  intro a
  split
  · rw [mul_left_comm _ (G a)]
    exact mul_le_mul_of_nonneg_left (shareCompare k j r G _ q h n hn).2 (h a)
  simp

def emptyFee (b : Bool) (a : Ticket) := if probe k j r a (.early j b) then (0:ℚ) else 1

theorem paidEmpty (b : Bool) (n : ℕ) :
    probeSweep k j r b n T = weightedSweep k j r (emptyFee k j r b) n T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [probeSweep,weightedSweep]
    apply congrArg avg
    funext a
    rw [emptyFee,ih]
    split <;> simp

#print axioms pivotEnclosure
#print axioms paidEmpty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
