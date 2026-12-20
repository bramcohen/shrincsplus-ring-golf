import Uniform2754CarrierSlotDecode

/-! Evaluate a menu with natural arithmetic only. The recursive suffix
is multiplied once per group, independently of the return split. -/
namespace Uniform2754.CarrierSlot
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2200000

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ j ∈ range n, f j := by
  induction n <;> simp [sumTo,sum_range_succ, *]

def value (B : ℕ) (r : Rate) (t : Ticks) (m : ℕ) :=
  sumTo (fun y => ticks t m y * B^partPos (splitPart r m y)) (m+1)

theorem eval_block (B : ℕ) (r : Rate) (t : Ticks) (m a : ℕ) (P : ℕ[X]) :
    (block r t m a P).eval B = a * value B r t m * P.eval B := by
  rw [block,eval_finsetSum,value,sumTo_eq,mul_sum,sum_mul]
  simp only [eval_mul,eval_C,eval_pow,eval_X,mul_assoc]

def packetValue (B : ℕ) (u : Rule) (t : ℕ → Ticks) (b : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | l+1,g => if g=0 then base^(l+1) else
      sumTo (fun k => if k < b then 0 else
        fraction (u.capacity k) g * value B (u.rate k) (t k) 1 *
          packetValue B u t b l (g-u.capacity k)) u.cut

theorem eval_packet (B : ℕ) (u : Rule) (t : ℕ → Ticks) (b l g : ℕ) :
    (packetPoly u t b l g).eval B = packetValue B u t b l g := by
  induction l generalizing g with
  | zero => simp [packetPoly,packetValue]
  | succ l ih =>
    rw [packetPoly,packetValue]
    split
    · exact eval_C
    rw [eval_finsetSum,sumTo_eq]
    refine sum_congr rfl fun k _ => ?_
    split
    · exact eval_zero
    rw [eval_block,ih]

def sortedValue (B : ℕ) (u : Rule) (t : ℕ → Ticks) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => 0
  | fuel+1,j,r,g => if u.ready j g then
      match u.stop j r g with
      | some l => r.factorial * base^(3-l) * packetValue B u t j l g
      | none => sumTo (fun m => if m=0 ∨ (m-1)*u.capacity j < g then
          r.choose m * value B (u.rate j) (t j) m *
            sortedValue B u t fuel (nextGrade j r m) (r-m) (g-m*u.capacity j)
        else 0) (r+1)
    else 0

theorem eval_sorted (B : ℕ) (u : Rule) (t : ℕ → Ticks) (fuel j r g : ℕ) :
    (sortedPoly u t fuel j r g).eval B = sortedValue B u t fuel j r g := by
  induction fuel generalizing j r g with
  | zero => simp [sortedPoly,sortedValue]
  | succ fuel ih =>
    rw [sortedPoly,sortedValue]
    split
    · cases u.stop j r g with
      | some l => simp only [eval_mul,eval_C,eval_packet]
      | none =>
        simp only [eval_finsetSum,sumTo_eq]
        refine sum_congr rfl fun m _ => ?_
        split
        · rw [eval_block,ih]
        exact eval_zero
    exact eval_zero

def menuValue (B : ℕ) (u : Rule) (t : ℕ → Ticks) (r g : ℕ) :=
  (if 0 < g ∧ ¬(u.ready 1 g = true ∧ u.stop 1 r g = some 0) then
    r.factorial * base^3 * value B (u.rate 0) (t 0) 1 else 0) +
  sortedValue B u t (u.cut+r+1) 1 r g

theorem eval_menu (B : ℕ) (u : Rule) (t : ℕ → Ticks) (r g : ℕ) :
    (menuPoly u t r g).eval B = menuValue B u t r g := by
  rw [menuPoly,eval_add,eval_sorted,menuValue,directPoly]
  split <;> simp only [eval_block,eval_one,mul_one,eval_zero]

theorem check {u : Rule} {t : ℕ → Ticks} (matchRate : Matches u t) (ok : Bounded u)
    (r g B : ℕ) (i : Index) (cap : ℕ)
    (room : menuValue 1 u t r g < B)
    (paid : read B (menuValue B u t r g) i * 2^52 ≤ cap * divisor r i) :
    amount counts Entry.price (menu u r g) i * 2^52 ≤ (cap : ℚ) :=
  decoded matchRate ok _ _ B _ _ (by rwa [eval_menu]) (by rwa [eval_menu])

#print axioms check
end
end Uniform2754.CarrierSlot
