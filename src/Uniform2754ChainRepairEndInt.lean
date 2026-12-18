import Uniform2754ChainRepairGuardInt
import Uniform2754ChainRepairCoverInt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Visits

def cardinal (m : ℕ) := m%2 + ((m/2)%2 + ((m/4)%2 + (m/8)%2))
theorem cardinalAll : ∀ i : Fin 16, cardinal i.val=(masks i).card := by decide +kernel
theorem cardinalEq (M : Set4) : cardinal (tag M)=M.card := by
  simpa only [Integers.tag,Equiv.apply_symm_apply] using cardinalAll (masks.symm M)

def bill (X : Profile) (D : ℕ) : Fare := fun i l r => norm (X i l r)/D

def allTop (X : Profile) (a h : ℕ) :=
  maxN (fun i => maxN (fun r => X i h r) 5) (a+1)

def exactEnd (X : Profile) (D : ℕ) : Profile :=
  fun N k d => totalPrice (mode 8 6 (k+d)) k d D (fun i m => X i (N-(k+d)) (cardinal m))

def finish (X : Profile) (D : ℕ) : Profile := fun N k d =>
  if k+d<18 then exactEnd X D N k d else
    6^d * ceilQ (allTop X (k+d) (N-(k+d))) D

def ready := ∀ k d,k+d<18 → gridOK (mode 8 6 (k+d)) k d

theorem lastUpper (X : Profile) (D : ℕ) (v : 0<D) (r : ready) (k h : ℕ) :
    Visits.quote 6 (bill X D) k h ≤ cash (total (finish X D)) k h := by
  have lo : ∀ N≤k+h,∀ a d,a+d≤N → a+d<18 →
      chart 8 6 (asAsk (bill X D)) N a d ≤ paid (exactEnd X D) N a d := by
    intro N _ a d _ l
    refine smallBound 8 6 N a d D (fun i m => X i (N-(a+d)) (cardinal m)) _
      (r _ _ l) v ?_
    intro i _ M
    rw [cardinalEq]
    exact le_rfl
  have hi : ∀ N≤k+h,∀ a≤N,18≤a → ∀ i≤a,∀ m≤4,
      bill X D i (N-a) m ≤ norm (allTop X a (N-a))/D := by
    intro N _ a _ _ i hi m hm
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    exact le_trans (maxNge (fun r => X i (N-a) r) m 5 (by omega))
      (maxNge (fun u => maxN (fun r => X u (N-a) r) 5) i (a+1) (by omega))
  refine (payLast (k+h) 6 18 _ _ _ (by decide) lo hi k h le_rfl).trans ?_
  rw [totalEq]
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [paid,finish]
  split
  · exact le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left (upperScaled _ _ v) (by positivity)) ?_
  simp [norm,mul_div_assoc]
#print axioms lastUpper

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

