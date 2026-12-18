import Alias29ContactsPairTapeLoop
import Alias29ContactsPairTapeRows
import Alias29ContactsPairTapeFinish
import Alias29ContactsPairCapQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000

variable (A : Lookup) (h : Complete A) (u q D : ℕ)
theorem guardedLe (C : Tape.Rates) (w i j : Bool) (k x y z : ℕ) :
    (if w then C true (Tape.flag i j) k 0 0 0 else C false (Tape.flag i j) k x y z)
       ≤ Tape.guarded C w (Tape.flag i j) k x y z := by
  let a := fun g => if w then C true g k 0 0 0 else C false g k x y z
  suffices ∀ g, a g ≤ if g=1 then max (a 0) (a 1) else a g from this _
  intro g
  split
  · subst g;exact Nat.le_max_right _ _
  exact le_rfl

theorem peel (b : ℕ) (hb : b<11) : Tape.bill A u q D b =
    Tape.step A u b q D (Tape.bill A u q D (b+1)) := by
  rw [Tape.bill,Tape.bill,show 11-b=11-(b+1)+1 by omega,Tape.roll,show 10-(11-(b+1))=b by omega]

include h in
theorem compact (hu : Width u) :
    Compact u q (2^192) 6 D 7 (fun b => unpackBill (Tape.bill A u q D b)) := by
  constructor
  · exact fun _ _ => flatTape _
  · intro w i j v hv a
    apply le_trans (endChecked q _ (by positivity) w i j v hv)
    apply mul_le_mul_of_nonneg_right _ (by unfold totalDen baseEnd;positivity)
    exact Int.ofNat_le.mpr (guardLe q v hv a.2.1 w i j)
  · intro b hb i j v hv a
    apply le_trans (priceLocal A h (Tape.bill A u q D (b+1)) u b q D v i j hu hb hv a.2.1)
    apply Nat.mul_le_mul_right
    rw [peel _ _ _ _ _ hb]
    exact guardedLe (Tape.step A u b q D (Tape.bill A u q D (b+1))) false i j v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz)
  · intro b hb i j k hk
    apply le_trans (priceWide A h (Tape.bill A u q D (b+1)) u b q D i j k hk)
    apply Nat.mul_le_mul_right
    rw [peel _ _ _ _ _ hb]
    exact guardedLe (Tape.step A u b q D (Tape.bill A u q D (b+1))) true i j k 0 0 0

include h in
theorem resultChecked (k : Fin 3) (seen : Bool)
    (y : Tape.result A (Event.width k) q D seen ≤ Capped.proposed k.val q * (Event.width k)^q) :
    Capped.Checked k q seen := by
  apply Capped.finish k seen (compact A h _ q D (widthOK k))
  simp only [Tape.result,Tape.start,seriesAcc,chooseEq] at y
  exact y
#print axioms resultChecked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
