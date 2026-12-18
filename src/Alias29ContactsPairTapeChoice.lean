import Alias29ContactsPairTapeEq
import Alias29ContactsPairPressure
import Alias29ContactsPairWideSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11000
theorem peakLe (x : ℕ → ℕ) (d e : ℕ) (h : e≤d) : x e ≤ Tape.peak x d := by
  induction d with
  | zero => obtain rfl : e=0 := (by omega); exact le_rfl
  | succ d ih =>
    rw [Tape.peak]
    rcases eq_or_lt_of_le h with rfl|h
    · exact le_max_left _ _
    exact le_max_of_le_right (ih (by omega))

variable (A : Lookup) (h : Complete A) (B : Tape.Rates) (u b q D : ℕ) (v : Window) (i j : Bool)
include h in
theorem chargeLe (hv : validState v q) (p : promote v=v) (d e : ℕ) (he : e≤d) :
    quoteAt u b q v i j (nextBill 6 D false (unpackBill B)) 7 d e ≤
    if d<D then Tape.charge A u b B false false (Tape.flag i j) v.k (classCode v.x v.tx)
        (Tape.clipped (q-v.k-v.x) d (classCode v.y v.ty)) d e
    else Tape.tailCost A u b B (Tape.flag i j) v.k d := by
  have eq : decide (Tape.flag i j=2)=i := by cases i <;> cases j <;> rfl
  rw [←quoteEqLocal A _ _ _ _ _ _ _ _ _ h he,←slabPayEq A h,←actualGain B d q D i j false v hv p]
  split
  · rename_i hd
    rw [Tape.charge,eq,decide_eq_false (not_le.mpr hd)]; exact le_rfl
  rename_i hd
  apply le_trans _ (peakLe _ _ e he)
  rw [Tape.charge,eq,decide_eq_true (le_of_not_gt hd),Bool.false_or,flatGain B]
#print axioms chargeLe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
