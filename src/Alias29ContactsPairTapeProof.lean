import Alias29ContactsPairTapeLoop
import Alias29ContactsPairTapeRows
import Alias29ContactsPairTapeEnd
import Alias29ContactsPairTapeEq
import Alias29ContactsPairCapEnd
import Alias29ContactsPairCapQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
section
theorem capCellEq (k : ℕ) (i : Bool) (r : ℕ) : Tape.cellInt k i r = cellInt k i r := by
  by_cases h : k≥4 ∨ r≥4
  · rw [Tape.cellInt,cellInt,if_pos h,if_pos h] <;> first | rfl | omega
  push Not at h
  obtain ⟨hk,hr⟩ := h
  interval_cases k <;> interval_cases r <;> rfl

theorem chargeTape (k : ℕ) (i : Bool) (L : List ℕ) (r : ℕ) :
    Tape.chargeInt k i L r = chargeInt k i L r := by
  induction L generalizing r with
  | nil => exact capCellEq k i r
  | cons a L ih => rw [Tape.chargeInt,chargeInt,ih,ih];rfl

theorem broadTape (n : ℕ) : Tape.broadRates n = broadRates n := by
  have e (m t : ℕ) : Tape.broadList m t = broadList m t := by
    induction m generalizing t with
    | zero => rfl
    | succ m ih => rw [Tape.broadList,broadList,ih]
  rw [Tape.broadRates,broadRates,e]

variable (q : ℕ) (v : Window) (h : validState v q) (p : promote v=v)
include h p
theorem massEnd (r : ℕ) (hr : 0<r) :
    Tape.mass (q-v.k-v.x) (classCode v.y v.ty) (classCode v.z v.tz) r =
      massUnit v q (fun s => endUnit s ^ r) := by
  have y := keyTag h.2.1 (congrArg Window.ty p)
  have z := keyTag h.2.2.1 (congrArg Window.tz p)
  have a : endUnit (reserveStatus v) = if v.z=4 then 2 else 1 := by unfold reserveStatus;split <;> rfl
  have b : endUnit (fictive 1 1)=0 := rfl
  have c : endUnit .centered=0 := rfl
  simp only [Tape.mass,y.1,y.2.1,z.1,z.2.1,massUnit,totalView,blockProduct,palette,toAdd_mul,
    toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,a,b,c,zero_pow hr.ne',mul_zero,zero_add]
  rfl

theorem capPair :
    (pairInteger v q).toNat =
      Tape.mass (q-v.k-v.x) (classCode v.y v.ty) (classCode v.z v.tz) 1 ^ 2 -
      Tape.mass (q-v.k-v.x) (classCode v.y v.ty) (classCode v.z v.tz) 2 := by
  rw [massEnd q v h p 1 (by decide),massEnd q v h p 2 (by decide),pairInteger]
  simp only [pow_one,←Nat.cast_pow,Int.toNat_sub]
#print axioms capPair
theorem guardLe (w i j : Bool) : guardBill q (2^192) w i j v ≤ unpackBill (Tape.finish q) w i j v := by
  have x := keyTag h.1 (congrArg Window.tx p)
  have y := keyTag h.2.1 (congrArg Window.ty p)
  have z := keyTag h.2.2.1 (congrArg Window.tz p)
  let f := Tape.flag i j
  have m : guardBill q (2^192) w i j v = if w then Tape.finish q true f v.k 0 0 0 else
    Tape.finish q false f v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz) := by
    have e : Tape.endRates (q-v.k-v.x) (classCode v.y v.ty) (classCode v.z v.tz) = endRates v q := by
      simp only [Tape.endRates,endRates,y.1,y.2.1,z.1,z.2.1]
    cases w <;> cases i <;> cases j <;>
      simp only [guardBill,capList,capMult,Tape.finish,f,Tape.flag,Bool.false_eq_true,if_false,if_true,
        x.1,broadTape,e,chargeTape,capPair q v h p,decide_true] <;> rfl
  rw [m,unpackBill,Tape.guarded]
  have upper (a : ℕ → ℕ) (g : ℕ) : a g ≤ if g=1 then max (a 0) (a 1) else a g := by
    split
    · subst g;exact Nat.le_max_right _ _
    exact le_rfl
  exact upper (fun g => if w then Tape.finish q true g v.k 0 0 0 else
      Tape.finish q false g v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz)) f
#print axioms guardLe
end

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
