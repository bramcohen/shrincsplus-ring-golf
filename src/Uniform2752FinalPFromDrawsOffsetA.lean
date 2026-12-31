import Uniform2752FinalPDiagDischarge
import Uniform2754HeaderPWindows
import Uniform2754DrawPrice
import Alias29Moment
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29HighReplay
import Alias29ExternalFees
import Alias29Trajectories
import MomentMean
import Alias29Conditional
import Alias29Totals
import Alias29ContactsBill
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29 Moment
open ShrincsGolfCandidate.CodeW Batch _root_.Alias29.Digest LocalLaw
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
def clipperAt (w0 v : ℚ) := Moment.cut w0 v / 2^127
theorem clipperAt_zero {w0 : ℚ} (hw0 : 0 < w0) : clipperAt w0 0 = 0 := by
 unfold clipperAt Moment.cut
 rw [min_eq_left (by linarith : (0:ℚ) ≤ 2*w0),zero_div]
theorem clipperAt_pos {w0 : ℚ} (hw0 : 0 < w0) (v : ℚ) (hv : 0 ≤ v) : 0 ≤ clipperAt w0 v :=
 div_nonneg (le_min hv (by linarith)) (by positivity)
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
namespace TableLaw
theorem binaryAt {d : Grid B} (a : TableLaw d) (w0 : ℚ) (hw0 : 0 < w0)
  (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (μ : Law I) (x : Place → I → ℚ)
  {t : K → Carry} (h : a.Replay w ν m μ x t) (j l : Place) (ne : j ≠ l) :
  μ.ev (fun i => Moment.lit w0 x j i * Moment.lit w0 x l i) =
   ν.ev (fun k => roll (m k).law (fun u =>
    masked tier (fun z => (m z).allowed) (d.test (clipperAt w0)) k j (u j) *
    masked tier (fun z => (m z).allowed) (d.test (clipperAt w0)) k l (u l)) (2^40+w.cap) (fun _ => 0)) := by
 refine (h (fun v => clipperAt w0 (v j)*clipperAt w0 (v l))).trans ?_
 congr 1
 funext k
 rw [conditioned]
 refine congrArg (fun f => roll (m k).law f (2^40+w.cap) (fun _ => 0)) ?_
 funext u
 exact (FitsCert.two (fun i : Place => Bucket (u i)) j l ne (fun z => clipperAt w0 (a.readAt m k u j z))
  (fun z => clipperAt w0 (a.readAt m k u l z))).trans
  (congrArg₂ (· * ·) (a.atOne m k u j (clipperAt w0) (clipperAt_zero hw0) (clipperAt_pos hw0))
    (a.atOne m k u l (clipperAt w0) (clipperAt_zero hw0) (clipperAt_pos hw0)))
#print axioms binaryAt
end TableLaw
#print axioms clipperAt_zero
#print axioms clipperAt_pos
end
end Short2755.Primary.RootGame.Alias29.Load
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000
theorem cutAt_scale (P : _root_.Alias29.U2754.DigestP.Point) (w0 v : ℚ) :
  Moment.cut (ratio P * w0) (ratio P * v) = ratio P * Moment.cut w0 v := by
 unfold Moment.cut
 rw [mul_min_of_nonneg _ _ (ratio_pos P).le,mul_left_comm (2:ℚ)]
theorem feeAt_scale (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ} (hw0 : 0 < w0) (v : ℚ) :
  Moment.fee (ratio P * w0) (ratio P * v) = ratio P * Moment.fee w0 v := by
 unfold Moment.fee
 rw [cutAt_scale P]
 have h := (ratio_pos P).ne'
 have w : w0 ≠ 0 := hw0.ne'
 field_simp
 try ring
theorem litAt_scale {I J : Type} (x : J → I → ℚ) (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ} :
  Moment.lit (ratio P * w0) (liftScore x P) = liftScore (Moment.lit w0 x) P := by
 funext j i
 simp only [Moment.lit,liftScore,cutAt_scale,mul_div_assoc]
theorem billAt_scale {I J : Type} [Fintype I] [Fintype J] (μ : Law I) (x : J → I → ℚ)
  (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ} (hw0 : 0 < w0) :
  μ.ev (Moment.bill (ratio P * w0) (liftScore x P)) = ratio P * μ.ev (Moment.bill w0 x) := by
 unfold Moment.bill liftScore
 simp only [feeAt_scale P hw0,←mul_sum,RootGame.mul]
theorem jointAt_scale {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (μ : Law I) (x : J → I → ℚ)
  (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ}
  (joint : pairs μ (Moment.lit w0 x) ≤ (1+1/10^6)*(μ.ev (sumAt (Moment.lit w0 x)))^2) :
  pairs μ (Moment.lit (ratio P * w0) (liftScore x P)) ≤
   (1+1/10^6)*(μ.ev (sumAt (Moment.lit (ratio P * w0) (liftScore x P))))^2 := by
 rw [litAt_scale x P,pair_scale,sum_scale,mul_pow,mul_left_comm (1+1/10^6:ℚ)]
 exact mul_le_mul_of_nonneg_left joint (sq_nonneg _)
theorem fee_split_opt {w0 : ℚ} (hw0 : 0 < w0) {e s : ℚ} (he : 0 ≤ e) (hs : 0 ≤ s) :
  Moment.fee w0 (e+s) ≤ e + Moment.fee width s + (width/w0 - 1) * diagAt width s := by
 have hw : (0:ℚ) < width := by decide +kernel
 have hw' : width ≠ 0 := hw.ne'
 have hw0' : w0 ≠ 0 := hw0.ne'
 have hy : Moment.cut width s ≤ e + s := (min_le_left _ _).trans (le_add_of_nonneg_left he)
 have key := Moment.optimalAt hw0 hy
 have eq : e + Moment.fee width s + (width/w0 - 1) * diagAt width s =
   e + s - Moment.cut width s + (Moment.cut width s)^2/(4*w0) := by
  unfold Moment.fee diagAt
  field_simp
  try ring
 rw [eq]
 exact key
theorem ordDiag_nn (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : 0 ≤ ordDiag p := by
 unfold ordDiag
 exact sum_nonneg fun i _ => mul_nonneg (p.μ.pos i)
  (diagAt_nonneg (by decide +kernel : (0:ℚ) < width) _)
theorem ordTable {B : Type} [Fintype B] (g : Load.Grid B) (quoteDiag : Fin 3 → Fin 28 → ℚ)
  (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i) :
  g.sumFee ordDiag ≤ Reentry.tableCost quoteDiag := by
 rw [sumFee_split g ordDiag]
 exact Reentry.tableMono fun k i => cellDiag k i
theorem reg_arith {ρ r κ S T Bw z reserve a F L : ℚ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
  (hB : Bw ≤ r*(S + κ*T)) (diagL : ρ*T ≤ (F*L)/10^6)
  (regular : ρ*S + reserve ≤ a/10^6) (hz : z ≤ r*reserve) :
  ρ*Bw + z ≤ r*a/10^6 + κ*(r*(F*L))/10^6 := by
 calc ρ*Bw + z ≤ ρ*(r*(S + κ*T)) + r*reserve :=
       add_le_add (mul_le_mul_of_nonneg_left hB hρ) hz
  _ = r*(ρ*S + reserve) + r*κ*(ρ*T) := by ring
  _ ≤ r*(a/10^6) + r*κ*((F*L)/10^6) :=
      add_le_add (mul_le_mul_of_nonneg_left regular hr)
       (mul_le_mul_of_nonneg_left diagL (mul_nonneg hr hκ))
  _ = r*a/10^6 + κ*(r*(F*L))/10^6 := by ring
theorem close_arith {M c Bp z S O r a d F L κ Pool CF : ℚ}
  (est : M ≤ c + (Bp + z + S)/2^127 + O)
  (reg : Bp + z ≤ r*a/10^6 + κ*(r*(F*L))/10^6)
  (heavyB : O ≤ r*r*d/10^6/2^127 + CF)
  (limit : (r*a + r*r*d)/10^6 ≤ Pool) :
  M ≤ c + (Pool + S + CF*2^127 + F*κ*(r*L)/10^6)/2^127 := by
 have h1 : (Bp + z + S)/2^127 ≤ (r*a/10^6 + κ*(r*(F*L))/10^6 + S)/2^127 :=
  div_le_div_of_nonneg_right (by linarith only [reg]) (by positivity)
 have h2 : (r*a/10^6 + κ*(r*(F*L))/10^6 + S)/2^127 + (r*r*d/10^6/2^127 + CF) ≤
   (Pool + S + CF*2^127 + F*κ*(r*L)/10^6)/2^127 := by
  have e : (r*a/10^6 + κ*(r*(F*L))/10^6 + S)/2^127 + (r*r*d/10^6/2^127 + CF) =
    ((r*a + r*r*d)/10^6 + κ*(r*(F*L))/10^6 + S + CF*2^127)/2^127 := by ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have ident : κ*(r*(F*L))/10^6 = F*κ*(r*L)/10^6 := by ring
  linarith only [limit,ident]
 linarith only [est,h1,heavyB,h2]
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
#print axioms cutAt_scale
#print axioms feeAt_scale
#print axioms litAt_scale
#print axioms billAt_scale
#print axioms jointAt_scale
#print axioms fee_split_opt
#print axioms ordDiag_nn
#print axioms ordTable
#print axioms reg_arith
#print axioms close_arith
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
