import SignLogOwnerRows2752
import SignLogCapChildPool2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (slotsF)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
set_option autoImplicit false
set_option maxHeartbeats 1500000

def rowCap : List Nat → Nat → Nat → Nat
  | [],_,_ => 0
  | c::cs,i,j => if j < 2*i then c else rowCap cs (2*i) j

def rowPrior : List Nat → Nat → Nat → Nat
  | [],_,_ => 0
  | c::cs,i,j => if j < 2*i then (j-i)*c else i*c + rowPrior cs (2*i) j

def rowTotal : List Nat → Nat → Nat
  | [],_ => 0
  | c::cs,i => i*c + rowTotal cs (2*i)

theorem rowPrior_self (cs : List Nat) (i : Nat) (pos : 0 < i) : rowPrior cs i i = 0 := by
  cases cs with
  | nil => rfl
  | cons => rw [rowPrior,if_pos (by omega),Nat.sub_self,Nat.zero_mul]

theorem rowPrior_step (cs : List Nat) (i j : Nat) (pos : 0 < i) (lo : i ≤ j) :
    rowPrior cs i (j+1) = rowPrior cs i j + rowCap cs i j := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [rowPrior,rowPrior,rowCap]
    by_cases earlier : j < 2*i
    · rw [if_pos earlier,if_pos earlier]
      split
      · rw [show j+1-i = j-i+1 by omega,Nat.succ_mul]
      · rw [show j+1 = 2*i by omega,rowPrior_self cs _ (by omega),Nat.add_zero,
          ← Nat.succ_mul,show (j-i).succ = i by omega]
    · rw [if_neg (by omega : ¬ j+1 < 2*i),if_neg earlier,if_neg earlier,
        ih _ (by omega) (by omega),Nat.add_assoc]

theorem rowPrior_bound (cs : List Nat) (i j : Nat) :
    rowPrior cs i j ≤ rowTotal cs i := by
  induction cs generalizing i with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [rowPrior,rowTotal]
    split
    · exact le_trans (Nat.mul_le_mul_right c (by omega)) (Nat.le_add_right _ _)
    · exact Nat.add_le_add_left (ih _) _

def childLayout (h : Height) : ChildLayout h.value.toNat where
  height := by cases h <;> decide
  cap := rowCap (caps h) 1
  prior := rowPrior (caps h) 1
  start := by cases h <;> rfl
  step i hi := rowPrior_step _ _ _ (by decide) (by omega)
  bound i _ := by
    have total : rowTotal (caps h) 1 = slotsF h.value.toNat := by cases h <;> rfl
    rw [← total]
    exact rowPrior_bound _ _ _

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
