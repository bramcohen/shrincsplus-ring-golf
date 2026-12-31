import Uniform2754FinalCases
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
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
section
variable (a : SetData) (t : Carry)
def good (x : Answer) := Draw2754.check Search.bare t x && decide ((Draw2754.read x).1 ∈ a.s)
def freq := odds Search.bare * ((size a.s:ℚ)/(29*(Z:ℚ)))
theorem freq_pos : 0 < freq a := mul_pos (Draw2754.pos _) (div_pos (sizePos a) (by decide +kernel))
theorem draw (f : Place → Ticket → ℚ) :
  umean Answer (fun x => if good a t x then f (Draw2754.read x).1 (Draw2754.read x).2 else 0) =
   freq a * visit a f := by
 let g := fun (j : Place) (x : Ticket) => if j ∈ a.s then f j x else (0:ℚ)
 have e : (fun x => if good a t x then f (Draw2754.read x).1 (Draw2754.read x).2 else 0) =
   oneDraw Search.bare t g := by
  rw [←Draw2754.draw]
  funext x
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,g,ite_and]
 rw [e,exactDraw,freq,mul_assoc,visit]
 apply congrArg (odds Search.bare * ·)
 rw [Law.ev,Law.ev,mul_sum]
 apply sum_congr rfl
 intro j _
 rw [rate0]
 change _ = _ * (((if j ∈ a.s then _root_.Alias29.rawMass j else 0:ℕ):ℚ) / size a.s * _)
 by_cases h : j ∈ a.s
 · simp only [g,if_pos h]
   have ne := (sizePos a).ne'
   field_simp
 · simp only [g,if_neg h,umean_const,Nat.cast_zero,zero_div,mul_zero,zero_mul]
theorem freq_eq :
  umean Answer (fun x => if good a t x then 1 else 0) = freq a := by
 rw [draw a t (fun _ _ => 1),visit]
 simp only [umean_const,RootGame.const,mul_one]
def live := univ.filter (fun x => good a t x = true)
end
variable {f : Failures} (h : usable f) (t : Carry)
def miss (x : Answer) := Draw2754.check Search.bare t x && !(good (lowerData h) t x)
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
