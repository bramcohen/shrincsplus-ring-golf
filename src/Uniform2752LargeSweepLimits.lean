import Uniform2752LargeSweepWalk

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

/-- Block zero has no arrivals. Only its width-16 case has free exits. -/
def feasible (b : Fin 11) (c h : Fin 30) (m : Fin 15) : Prop :=
  c.val ≤ (if b.val = 0 then 29 else if b.val = 1 then 15 else 12) ∧
  h.val ≤ (if b.val = 0 then 15 else 12) ∧
  (b.val = 0 → m.val = 0) ∧ h.val ≤ c.val + m.val

def allowance (k : Fin 3) (b : Fin 11) : ℕ :=
  if k.val = 0 ∧ b.val = 0 then 2 else 0

def exitIndex (k : Fin 3) (b : Fin 11) (c h : Fin 30) (m : Fin 15) : Fin 30 :=
  if b.val < 9 then Fin.ofNat 30 (c.val + m.val - h.val - allowance k b) else 0

theorem exit_small {b : Fin 11} {c h : Fin 30} {m : Fin 15} (ok : feasible b c h m) :
    c.val + m.val ≤ 29 := by
  unfold feasible at ok
  split_ifs at ok <;> omega

theorem exit_iff (k : Fin 3) (b : Fin 11) (c h : Fin 30) (m : Fin 15) (L : ℕ)
    (ok : feasible b c h m) :
    (exitIndex k b c h m).val ≤ L ↔
      c.val + m.val ≤ h.val + (if b.val < 9 then L + allowance k b else 29) := by
  have top := exit_small ok
  have small : c.val + m.val - h.val - allowance k b < 30 := by omega
  by_cases hb : b.val < 9
  · rw [exitIndex,if_pos hb,if_pos hb]
    change (c.val + m.val - h.val - allowance k b) % 30 ≤ L ↔ _
    rw [Nat.mod_eq_of_lt small]
    omega
  · simp only [exitIndex,if_neg hb,Fin.val_zero]
    omega

open scoped Classical in
def byArrivals (k : Fin 3) (b : Fin 11) (v : Fin 30 → Fin 30 → Fin 15 → ℚ)
    (hv : ∀ c h m, 0 ≤ v c h m) : Block (Fin 30) where
  mass c h d := ∑ m, if feasible b c h m ∧ exitIndex k b c h m = d then v c h m else 0
  nonneg c h d := sum_nonneg fun m _ => by split; exacts [hv c h m,le_rfl]

open scoped Classical in
theorem capped_arrivals (k : Fin 3) (b : Fin 11) (v : Fin 30 → Fin 30 → Fin 15 → ℚ)
    (hv : ∀ c h m, 0 ≤ v c h m) (c h : Fin 30) (L : ℕ) :
    (∑ d : Fin 30, if d.val ≤ L then (byArrivals k b v hv).mass c h d else 0) =
      ∑ m, if feasible b c h m ∧
        c.val + m.val ≤ h.val + (if b.val < 9 then L + allowance k b else 29)
        then v c h m else 0 := by
  have select (d : Fin 30) (f : Fin 15 → ℚ) :
      (if d.val ≤ L then ∑ m, f m else 0) = ∑ m, if d.val ≤ L then f m else 0 := by
    by_cases hd : d.val ≤ L <;> simp [hd]
  simp only [byArrivals,select]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single_of_mem (exitIndex k b c h m) (mem_univ _)]
  · by_cases ok : feasible b c h m
    · simp [ok,exit_iff k b c h m L ok]
    · simp [ok]
  · intro d _ ne
    simp [Ne.symm ne]

#print axioms capped_arrivals
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
