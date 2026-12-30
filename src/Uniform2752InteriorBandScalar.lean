import Uniform2752InteriorBandTableEval

/-! Six direct delayed terms for ordinary transport. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates.Cache
set_option autoImplicit false

def active (b f i : Nat) : Bool :=
  let d := Nat.sub b i
  !(Nat.ble 1 d && Nat.ble d 3 &&
    Nat.beq (Nat.mod (Nat.div f (Nat.pow 2 (Nat.sub d 1))) 2) 0)

theorem active_eq (b f i : Nat) : active b f i = enabled b f i := by
  unfold active enabled
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  simp only [ne_eq,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq]
  change (¬ ((1 ≤ b-i ∧ b-i ≤ 3) ∧ f / 2^(b-i-1) % 2 = 0)) ↔ _
  split <;> simp <;> omega

def smallTake (v : Donors) (b f t : Nat) :=
  if active b f (Nat.div t 4) then v.getD t zero10 else zero10

theorem smallTake_eq (v : Donors) (b f t : Nat) (ht : t < 36) :
    smallTake v b f t = take v b f t := by
  change (if active b f (t/4) then v.getD t zero10 else zero10) = _
  unfold take
  rw [active_eq,if_neg (show ¬ t > 35 by omega)]
  simp only [enabled]
  split <;> rfl

def smallShort (T : Tables) (s b f : Nat) :=
  let a := Nat.div (Nat.sub s 10) 4
  let p := T.1.getD (Nat.sub s 10) (0,0,0)
  if active b f a then (if active b f (Nat.sub a 1) then p.2.2 else p.1)
  else if active b f (Nat.sub a 1) then p.2.1 else 0

theorem smallShort_eq (T : Tables) (s b f : Nat) : smallShort T s b f = short T s b f := by
  simp only [smallShort,active_eq]
  rfl

def smallLong (T : Tables) (s b f k : Nat) :=
  let t := Nat.sub s (Nat.add 14 k)
  if Nat.ble (Nat.add 14 k) s && active b f (Nat.div t 4) then (T.2.getD t []).getD k 0 else 0

theorem smallLong_eq (T : Tables) (s b f k : Nat) (hs : s < 46) :
    smallLong T s b f k = long T s b f k := by
  have h : ¬ s-(14+k) > 35 := by omega
  simp only [smallLong,active_eq,Bool.and_eq_true,Nat.ble_eq,long,h,or_false]
  change (if 14+k ≤ s ∧ enabled b f ((s-(14+k))/4) then _ else _) = _
  by_cases e : s < 14+k
  · simp [e,Nat.not_le.mpr e]
  · simp [e,Nat.le_of_not_gt e]

def scalar (T : Tables) (v : Donors) (s b f : Nat) :=
  let u := smallTake v b f (Nat.sub s 10)
  let r := if s < 11 then zero10 else smallTake v b f (Nat.sub s 11)
  let a := Nat.add (u.getD 0 0) (Nat.mul 3 (u.getD 1 0))
  let a := Nat.add (Nat.add a (r.getD 1 0)) (smallShort T s b f)
  let q := smallLong T s b f
  let d := Nat.add (Nat.add (Nat.add 0 (q 0)) (q 1)) (q 2)
  Nat.add a (Nat.add (Nat.add (Nat.add d (q 3)) (q 4)) (q 5))

theorem scalar_eq (T : Tables) (v : Donors) (s b f : Nat) (hs : s < 46) :
    scalar T v s b f = charge T v s b f := by
  have h (k : Nat) := smallLong_eq T s b f k hs
  have e := smallTake_eq v b f (Nat.sub s 10) (by change s-10 < 36; omega)
  have d := smallTake_eq v b f (Nat.sub s 11) (by change s-11 < 36; omega)
  simp only [scalar,h,smallShort_eq,e,d]
  rfl

#print axioms scalar_eq
end Uniform2752InteriorBandRates.Cache
