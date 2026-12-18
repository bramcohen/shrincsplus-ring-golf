import Alias29ContactsPairTapeEnd
import Alias29ContactsPairTapeEq
import Alias29ContactsPairCapEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
