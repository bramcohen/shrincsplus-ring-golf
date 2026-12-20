import Uniform2754CarrierSlotActive
import Uniform2754CarrierSlotSupport

/-! Pack the 14-bit quotes with the same return and ticket weights
as the integer policy evaluator. Duplicate quotes add before comparison. -/
namespace Uniform2754.CarrierSlot.Packed
open Polynomial IncompleteKronecker
noncomputable section
set_option maxHeartbeats 2200000

def tag (w : ℕ) : Index := (w/2^27%8,w/2^21%8,w/2^24%8)
def fee (w : ℕ) := w%16384 * 2^(w/16384%128)
def scale (i : Index) := 24 * 2^68 * 512^i.2.2
def quoted (B : ℕ) (ws : List ℕ) :=
  (ws.map fun w => (fee w * scale (tag w)) * B^pos (tag w)).sum

def cap (ws : List ℕ) (i : Index) :=
  (ws.map fun w => if tag w = i then fee w else 0).sum

theorem scale_eq (i : Index) : scale i * 2^52 = divisor 4 i := by
  rw [scale,divisor,mul_right_comm]
  exact congrArg (· * 512^i.2.2) (by decide : 24*2^68*2^52 = Nat.factorial 4 * base^3)

theorem pos_inj {i j : Index} (hi : Small i) (hj : Small j) :
    pos i = pos j ↔ i = j := by
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨x,y,z⟩
  simp only [pos,Small,Prod.mk.injEq] at *
  omega

theorem tag_small (w : ℕ) : Small (tag w) :=
  ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

def poly (ws : List ℕ) : ℕ[X] :=
  (ws.map fun w => C (fee w * scale (tag w)) * X ^ pos (tag w)).sum

theorem eval_poly (B : ℕ) (ws : List ℕ) : (poly ws).eval B = quoted B ws := by
  induction ws with
  | nil => simp [poly,quoted]
  | cons w ws ih =>
    change (C (fee w * scale (tag w)) * X ^ pos (tag w) + poly ws).eval B = _
    rw [eval_add,ih]
    simp [eval_mul,quoted]

theorem coeff_poly (ws : List ℕ) (i : Index) (small : Small i) :
    (poly ws).coeff (pos i) = cap ws i * scale i := by
  induction ws with
  | nil => simp [poly,cap]
  | cons w ws ih =>
    change (C (fee w * scale (tag w)) * X ^ pos (tag w) + poly ws).coeff (pos i) = _
    rw [coeff_add,coeff_C_mul,coeff_X_pow,ih]
    by_cases h : tag w = i
    · simp [cap,h,add_mul]
    have ne := mt (pos_inj small (tag_small w)).mp (Ne.symm h)
    simp [ne,h,cap]

theorem quoted_eq (ws : List ℕ) (i : Index) (small : Small i) (room : quoted 1 ws < radix) :
    read radix (quoted radix ws) i * 2^52 = cap ws i * divisor 4 i := by
  rw [read,← eval_poly,kron_decode _ _ (by rwa [eval_poly]),coeff_poly ws i small,mul_assoc,scale_eq]

theorem cap_eq (ws : List ℕ) (i : Index) :
    (cap ws i : ℚ) = amount tag (fun w => (fee w : ℚ)) ws i := by
  induction ws with
  | nil => simp [cap,amount]
  | cons w ws ih =>
    simp only [cap,amount,List.map_cons,List.sum_cons,Nat.cast_add] at *
    rw [ih]
    split <;> simp

#print axioms quoted_eq
end
end Uniform2754.CarrierSlot.Packed
