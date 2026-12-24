import Uniform2754FinalCases
import Uniform2754DrawPLaw
import Uniform2754DrawPPrice
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
section
theorem barePrice (P : _root_.Alias29.U2754.DigestP.Point) :
    _root_.Alias29.U2754.DigestP.odds P Search.bare =
      _root_.Uniform2754.Calls.DigestP.acceptance P := by
  rw [Draw2754P.odds_scale P,_root_.Short2755.Primary.RootGame.Alias29.External.Search.fullPrice,Draw2754P.full_mass P]
variable (P : _root_.Alias29.U2754.DigestP.Point) (a : SetData)
  (t : _root_.Alias29.U2754.DigestP.Carry P)
def good (x : Answer) := Draw2754P.check P Search.bare t x && decide ((Draw2754P.read P x).1 ∈ a.s)
def freq := _root_.Alias29.U2754.DigestP.odds P Search.bare * ((size a.s:ℚ)/(29*(Z:ℚ)))
theorem freq_pos : 0 < freq P a := mul_pos (Draw2754P.pos P _) (div_pos (sizePos a) (by decide +kernel))
theorem freq_hi : freq P a ≤ _root_.Uniform2754.Calls.DigestP.acceptance P := by
  unfold freq
  have e := div_le_one_of_le₀ (limits a).2 (by decide +kernel)
  exact (mul_le_of_le_one_right (Draw2754P.pos P _).le e).trans_eq (barePrice P)

theorem draw (f : Place → Ticket → ℚ) :
    umean Answer (fun x => if good P a t x then f (Draw2754P.read P x).1 (Draw2754P.read P x).2 else 0) =
      freq P a * visit a f := by
  let g := fun (j : Place) (x : Ticket) => if j ∈ a.s then f j x else (0:ℚ)
  have e : (fun x => if good P a t x then f (Draw2754P.read P x).1 (Draw2754P.read P x).2 else 0) =
      _root_.Alias29.U2754.DigestP.oneDraw P Search.bare t g := by
    rw [←Draw2754P.draw P Search.bare t g]
    funext x
    simp only [good,Bool.and_eq_true,decide_eq_true_eq,g,ite_and]
  rw [e,_root_.Alias29.U2754.DigestP.exactDraw,freq,mul_assoc,visit]
  apply congrArg (_root_.Alias29.U2754.DigestP.odds P Search.bare * ·)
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
    umean Answer (fun x => if good P a t x then 1 else 0) = freq P a := by
  rw [draw P a t (fun _ _ => 1),visit]
  simp only [umean_const,RootGame.const,mul_one]
end
variable (P : _root_.Alias29.U2754.DigestP.Point) {f : Failures} (h : usable f)
  (t : _root_.Alias29.U2754.DigestP.Carry P)
def miss (x : Answer) := Draw2754P.check P Search.bare t x && !(good P (lowerData h) t x)

theorem missMean :
    umean Answer (fun x => if miss P h t x then 1 else 0) =
    _root_.Alias29.U2754.DigestP.odds P Search.bare - freq P (lowerData h) := by
  refine Eq.trans (umean_congr (g:=fun x =>
    (if Draw2754P.check P Search.bare t x then (1:ℚ) else 0) + (-1)*(if good P (lowerData h) t x then 1 else 0)) ?_) ?_
  · intro x
    cases e : Draw2754P.check P Search.bare t x <;> simp [miss,good,e] <;> split <;> norm_num
  rw [umean_add,umean_mul_left,Draw2754P.unit,freq_eq]
  ring

#print axioms missMean
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
