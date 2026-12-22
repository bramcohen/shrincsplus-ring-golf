import Uniform2754LightReceiptLimits

/-! UNTESTED. Compare a charge by multiplication. The denominator is
independent of the costly numerator, so it may be checked separately. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan

def fitsCharge (x w : Nat × Nat) (b c : Nat) : Bool :=
  let s := stage b
  decide (x.1*w.1*s.1*10^15 ≤ c*(x.2*w.2*s.2))

theorem charge_le_of_fits (x w : Nat × Nat) (b c : Nat)
    (ok : fitsCharge x w b c = true) : charge x w b ≤ c := by
  simp only [fitsCharge, decide_eq_true_eq] at ok
  let d := x.2*w.2*(stage b).2
  change (x.1*w.1*(stage b).1*10^15 + d - 1) / d ≤ c
  change x.1*w.1*(stage b).1*10^15 ≤ c*d at ok
  by_cases zero : d = 0
  · simp [zero]
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero zero), Nat.succ_mul]
  omega

def fitsRow (P : Packed) (q : Nat) (v : Payload) (b : Nat) (i : Fin 3) (c : Nat) :=
  let A := fixedBill q v
  fitsCharge (ratio P q A b i) (A.weight i) b c

theorem receipt_le_of_fits (P : Packed) (q : Nat) (v : Payload) (limits : Rows) (c : Nat)
    (each : ∀ b, b < (if q = 3 then 7 else 8) → ∀ i,
      fitsRow P q v b i (limits b i) = true)
    (room : total q limits ≤ c * 10^6) :
    receipt P q v ≤ c :=
  receipt_le_of_rows P q v limits c
    (fun b hb i => charge_le_of_fits _ _ b _ (each b hb i)) room

#print axioms receipt_le_of_fits
end Uniform2754.LightNumericBill
