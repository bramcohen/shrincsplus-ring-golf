import Uniform2752FinalPDiagLemmas
import Uniform2752FinalPFromDrawsOffsetATrue
import Uniform2752FinalPCellDiagFirst
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
def rd (k : Fin 3) (i : Fin 28) (f : Block → ℚ) : ℚ :=
 (actualGrid.dist k i).ev (fun b => f (actualGrid.cell k i b))
theorem tableRead_eq (k : Fin 3) (i : Fin 28) (f : Block → ℚ) : tableRead f k i = rd k i f :=
 (cellMean k i f).symm
theorem rd_add (k : Fin 3) (i : Fin 28) (f g : Block → ℚ) : rd k i (fun p => f p + g p) = rd k i f + rd k i g := by
 unfold rd
 exact RootGame.add _ _ _
variable {C : Type} [Fintype C]
def fee1 (ν : Law C) (Z : C → ℚ) (θ : ℚ) : ℚ := ν.ev (fun c => Moment.fee θ (Z c))
def diag1 (ν : Law C) (Z : C → ℚ) : ℚ := ν.ev (fun c => Draw2754P.diagAt Moment.width (Z c))
def Th (t16 : ℚ) (r : ℕ) : ℚ := if r = 0 then 0 else t16 * 2^r / 2^16
theorem fee1_secant (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) {t1 t2 a b : ℚ} (h1 : 0 < t1) (h2 : 0 < t2)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
  fee1 ν Z (a*t1 + b*t2) ≤ a * fee1 ν Z t1 + b * fee1 ν Z t2 := by
 unfold fee1
 rw [← RootGame.mul,← RootGame.mul,← RootGame.add]
 exact RootGame.mono ν fun c => Draw2754P.DiagLemmas.fee_secant h1 h2 ha hb hab (hZ c)
theorem Th_sixteen (t16 : ℚ) : Th t16 16 = t16 := by
 unfold Th
 rw [if_neg (by norm_num)]
 ring
theorem Th_seventeen (t16 : ℚ) : Th t16 17 = 2 * t16 := by
 unfold Th
 rw [if_neg (by norm_num)]
 ring
theorem Th_shift (t16 : ℚ) {d : ℕ} (hd : d ≤ 15) :
  ((1:ℚ)/2)^d * t16 = Th t16 (16 - d) ∧ ((1:ℚ)/2)^d * (2*t16) = Th t16 (17 - d) := by
 have e1 : (2:ℚ)^16 = 2^(16-d) * 2^d := by rw [← pow_add]; congr 1; omega
 have e2 : (2:ℚ)^16 = 2^(17-d) * 2^d / 2 := by
  have h17 : (2:ℚ)^17 = 2^(17-d) * 2^d := by rw [← pow_add]; congr 1; omega
  have : (2:ℚ)^17 = 2 * 2^16 := by norm_num
  linarith
 have h1 : (16 - d) ≠ 0 := by omega
 have h2 : (17 - d) ≠ 0 := by omega
 constructor
 · symm
   unfold Th
   rw [if_neg h1,e1,one_div,inv_pow]
   field_simp
 · symm
   unfold Th
   rw [if_neg h2,e2,one_div,inv_pow]
   field_simp
   try ring
variable {ι : Type} [Fintype ι]
def Phi (a b : ℚ) (L : ℕ → ℚ) (d : ℕ) : ℚ := a * L (16 - d) + b * L (17 - d)
theorem root_fee (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) (L : ℕ → ℚ) (cap a b t16 : ℚ)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t16) (hwid : (a + 2*b) * t16 = Moment.width)
  (lane : ∀ r, r ≤ 48 → fee1 ν Z (Th t16 r) ≤ cap * L r) :
  fee1 ν Z Moment.width ≤ cap * Phi a b L 0 := by
 have w : Moment.width = a * Th t16 16 + b * Th t16 17 := by
  rw [Th_sixteen,Th_seventeen,← hwid]; ring
 rw [w]
 refine (fee1_secant ν Z hZ (by rw [Th_sixteen]; exact ht) (by rw [Th_seventeen]; linarith) ha hb hab).trans ?_
 have l1 := lane 16 (by norm_num)
 have l2 := lane 17 (by norm_num)
 unfold Phi
 simp only [Nat.sub_zero]
 nlinarith [mul_le_mul_of_nonneg_left l1 ha, mul_le_mul_of_nonneg_left l2 hb]
#print axioms rd_add
#print axioms fee1_secant
#print axioms Th_shift
#print axioms root_fee
end
end Short2755.Primary.RootGame.Alias29.Reentry
