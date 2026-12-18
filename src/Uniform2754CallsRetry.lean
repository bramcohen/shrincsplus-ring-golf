import Uniform2754Calls

/-! Retry induction over a finite transition kernel. A frame costs one call.
Only a genuine attempt can increment the failure count. The history passed to
the next frame may depend on the whole current outcome. -/
namespace Uniform2754.Calls.Retry
open Alt131 (ZR Z1 Z3)
open Uniform2754.Signing Finset BigOperators
noncomputable section
set_option maxHeartbeats 1800000

variable {H Ω : Type} [Fintype Ω]

structure Attempt (H : Type) where
  calls : ℕ
  retry : Option H

inductive Frame (H : Type) where
  | skip (next : H)
  | fresh (width : Width) (attempt : Attempt H)
  | old (attempt : Attempt H)

def Attempt.pay (a : Attempt H) (u : H → ℝ) :=
  R ^ a.calls * (match a.retry with | none => 1 | some h => u h)

def Frame.pay (x : Frame H) (v u : H → ℝ) : ℝ :=
  match x with
  | .skip h => v h
  | .fresh _ a | .old a => a.pay u

def Frame.skipped : Frame H → ℝ
  | .skip _ => 1
  | _ => 0

def Frame.newCost (w : Width) (u : ℝ) : Frame H → ℝ
  | .fresh i a => if i = w then a.pay (fun _ => u) else 0
  | _ => 0

def Frame.oldCost (u : ℝ) : Frame H → ℝ
  | .old a => a.pay (fun _ => u)
  | _ => 0

def widthIndex : Width → ℕ
  | .w16 => 0 | .w32 => 1 | .w64 => 2

def skipMass (j : ℕ) := 1 - acceptance + acceptance * (j * (6 / Z3) : ℚ)
def newBill (w : Width) (u : ℚ) := acceptance * wt (widthIndex w) * z w.row * fresh u
def oldBill (j : ℕ) (u : ℚ) :=
  acceptance * (j * (6 / Z3) * (6 / Z1) / 512 : ℚ) * (z 15 * reused u)

/-- Disjoint frame contributions before charging the frame hash. These
obligations are local to each history and remaining fuel. -/
structure Law (draw : Ω → Frame H) (j : ℕ) : Prop where
  skip : (𝔼 x, (draw x).skipped) ≤ (skipMass j : ℝ)
  newBound : ∀ w, (𝔼 x, (draw x).newCost w (Uq (j+1))) ≤
    (newBill w (Uq (j+1)) : ℝ)
  oldBound : (𝔼 x, (draw x).oldCost (Uq (j+1))) ≤ (oldBill j (Uq (j+1)) : ℝ)

private theorem pay_mono (a : Attempt H) {u : H → ℝ} {b : ℝ}
    (hu : ∀ h, u h ≤ b) : a.pay u ≤ a.pay (fun _ => b) := by
  unfold Attempt.pay
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans rate_one) _)
  cases a.retry with
  | none => exact le_rfl
  | some h => exact hu h

private theorem split_pay (x : Frame H) {v u : H → ℝ} {a b : ℝ}
    (hv : ∀ h, v h ≤ a) (hu : ∀ h, u h ≤ b) :
    x.pay v u ≤ x.skipped * a + x.newCost .w16 b + x.newCost .w32 b +
        x.newCost .w64 b + x.oldCost b := by
  cases x with
  | skip h => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using hv h
  | fresh w t =>
    cases w <;> simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using pay_mono t hu
  | old t => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using pay_mono t hu

private def combined (j : ℕ) (a b : ℚ) :=
  skipMass j * a + newBill .w16 b + newBill .w32 b + newBill .w64 b + oldBill j b

private theorem combine (j : ℕ) (a b : ℚ) :
    ZR * combined j a b = step j a b := by
  simp only [combined,skipMass,newBill,oldBill,step,avg,Width.row,widthIndex]
  ring

theorem Law.bound {draw : Ω → Frame H} {j : ℕ} (law : Law draw j) (hj : j < 26)
    {v u : H → ℝ} (hv : ∀ h, v h ≤ (Uq j : ℝ))
    (hu : ∀ h, u h ≤ (Uq (j+1) : ℝ)) :
    R * (𝔼 x, (draw x).pay v u) ≤ (Uq j : ℝ) := by
  have ha : 0 ≤ (Uq j : ℝ) := by exact_mod_cast zero_le_one.trans (signs.2.1 j hj.le)
  have e : (𝔼 x, (draw x).pay v u) ≤ (combined j (Uq j) (Uq (j+1)) : ℝ) := by
    refine (Finset.expect_le_expect (s := Finset.univ) fun x _ =>
      split_pay (draw x) hv hu).trans ?_
    rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,expect_add_distrib,←expect_mul]
    unfold combined
    rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right law.skip ha) (law.newBound .w16))
      (law.newBound .w32)) (law.newBound .w64)) law.oldBound
  by_cases c : 0 ≤ (combined j (Uq j) (Uq (j+1)) : ℝ)
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans rate_one)
      (e.trans (le_of_not_ge c))).trans ha
  refine (mul_le_mul_of_nonneg_left e (zero_le_one.trans rate_one)).trans ?_
  refine (mul_le_mul_of_nonneg_right Alias29.Signing.rate_le c).trans ?_
  rw [← Rat.cast_mul,combine]
  exact Rat.cast_le.mpr (exact_level j hj)

def run (draw : ℕ → ℕ → H → Ω → Frame H) : ℕ → ℕ → H → ℝ
  | 0, _, _ => 1
  | n+1, j, h => if j < 26 then
      R * (𝔼 x, (draw n j h x).pay (run draw n j) (run draw n (j+1)))
    else 1

theorem run_le (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → Law (draw n j h) j)
    (n j : ℕ) (hj : j ≤ 26) (h : H) : run draw n j h ≤ (Uq j : ℝ) := by
  induction n generalizing j h with
  | zero => simpa [run] using (Rat.cast_le (K := ℝ)).mpr (signs.2.1 j hj)
  | succ n ih =>
    rw [run]
    split
    · rename_i lt
      exact (law n j h lt).bound lt (ih j hj) (ih _ lt)
    · simpa using (Rat.cast_le (K := ℝ)).mpr (signs.2.1 j hj)

theorem moment (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → Law (draw n j h) j)
    (n : ℕ) (h : H) {top : ℝ} (ht : 0 ≤ top) (htop : top ≤ (z 0 : ℝ)) :
    top * R * run draw n 0 h < (2 : ℝ)^16 := by
  have hr := zero_le_one.trans rate_one
  have hU : 0 ≤ (Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (signs.2.1 0 (by decide))
  refine (mul_le_mul_of_nonneg_left (run_le draw law n 0 (by decide) h)
    (mul_nonneg ht hr)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul htop Alias29.Signing.rate_le hr (ht.trans htop)) hU).trans_lt ?_
  exact_mod_cast moment_lt

#print axioms moment
end
end Uniform2754.Calls.Retry
