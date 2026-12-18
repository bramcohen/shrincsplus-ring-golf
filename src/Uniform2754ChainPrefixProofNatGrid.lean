import Uniform2754ChainPrefixProofPacked
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed


namespace Packed
open _root_.Alias29.Radix


abbrev Pair := Bool → ℕ
def old (u b : ℕ) : Pair := fun _ => num u b
def band (D a v : ℕ) : Pair := fun j =>
  (if j then if a=3 then 1 else v else if a=2 ∧ v≠4 then 0 else v) * (D/2048)
def cohort (D a t cnt : ℕ) : List Pair :=
  match cnt with
  | 0 => []
  | n+1 => band D a (budget t) :: List.replicate n (band D a 1)
def detail (u b n : ℕ) (w : Window) :=
  cohort (den u b) 2 w.ty w.y ++ (cohort (den u b) 3 w.tz w.z ++
    List.replicate (n-w.k-w.x-w.y-w.z) (old u b))
def pool (u b n k r : ℕ) :=
  List.replicate (min 2 r) (band (den u b) 0 4) ++
    (List.replicate (r-min 2 r) (band (den u b) 0 1) ++ List.replicate (n-k-r) (old u b))

theorem divisible (u b : ℕ) : 2048 ∣ den u b := by
  unfold den
  split_ifs <;> first | exact dvd_mul_of_dvd_left (by decide) _ | decide

theorem scaledBand {D : ℕ} (h : 0<D) (e : 2048 ∣ D) (a t v : ℕ) :
    fraction D (band D a v) = Fine.quoteRate a t v := by
  have mul (k : ℕ) : ((k*(D/2048):ℕ):ℚ)/D = (k:ℚ)/2048 := by
    obtain ⟨z,rfl⟩ := e
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2048)]
    have hz : 0<z := by omega
    push_cast
    field_simp
  unfold fraction band Fine.quoteRate
  ext <;> simp only [Bool.false_eq_true,if_false,if_true,mul] <;> split <;> norm_num

theorem fresh (u b : ℕ) : fraction (den u b) (old u b) = (startRate u b,startRate u b) := rfl

theorem cohortEq {D : ℕ} (h : 0<D) (e : 2048 ∣ D) (a t n : ℕ) :
    (cohort D a t n).map (fraction D) = Fine.group a t n := by
  cases n <;> simp [cohort,Fine.group,stack,scaledBand h e a t]

theorem detailEq (u b n : ℕ) (w : Window) (h : 0 < den u b) :
    (detail u b n w).map (fraction (den u b)) = Fine.grid n u b w := by
  simp [detail,Fine.grid,cohortEq h (divisible u b),fresh]

theorem poolEq (u b n k r : ℕ) (h : 0 < den u b) :
    (pool u b n k r).map (fraction (den u b)) = Coarse.grid n u b k r := by
  simp [pool,Coarse.grid,scaledBand h (divisible u b) 0 0,fresh,Fine.quoteRate,Coarse.each]

#print axioms detailEq
#print axioms poolEq
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
