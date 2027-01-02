import Uniform2754CallsRetry

/-!
Statement and proofs; built by the lead before landing.

The retry induction of `Uniform2754ChainServiceNewRerun`, for any signing sheet. A `Sheet` is the
data of one tariff: the sixteen power rows `ws` `(a, b, c, d, e)`, the 27 levels `U` (scaled by
`10^6`), the layer offers `sr` (scaled by `10^10`), the reject parameters `q` (scaled by `10^7`),
the rate bits, and the sheet literals `acc`, `wt`, `z1`, `z3`, `zr`. The definitions `z`, `Sr`,
`sib`, `zT`, `zC`, `rate`, `f`, `Uq`, `avg`, `fresh`, `reused` and `step` are the NewTariff ones
with that data in place of the constants.

* `Sheet.Valid`: the 26 level inequalities, `1 ≤ Uq j` for `j ≤ 26`, the moment `z 0·zr·Uq 0 < 2^16`,
  `ZR ≤ zr`, sixteen rows, the power-row check of `ws_ok`, and `a₀ ≤ BUDGET_SIGN` for the first row.
* `Sheet.check : Bool := decide S.Valid`, with soundness `Sheet.check_sound`.
* For a valid sheet: `Law.bound`, `run_le`, `moment` and `row_bound`, as in NewRerun and NewTariff;
  `remaining` gives `R · run ≤ R^(BUDGET_SIGN − a₀)`, with `a₀` the first row's exponent.

The NewTariff instance is in `Uniform2752TariffRerunNew`.
-/
set_option autoImplicit false

namespace Uniform2752.Service.TariffRerun
open Alt131 (BUDGET_SIGN ZR)
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Retry (Frame Attempt widthIndex run)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- The data of one signing sheet. -/
structure Sheet where
  ws : List (ℕ × ℕ × ℕ × ℕ × ℕ)
  U : List ℕ
  sr : ℕ → ℕ
  q : ℕ → ℕ
  bits : ℕ → ℕ
  acc : ℚ
  wt : ℕ → ℚ
  z1 : ℕ
  z3 : ℕ
  zr : ℚ

namespace Sheet
variable (S : Sheet)

def z (i : ℕ) : ℚ := let x := S.ws.getD i (0,0,0,1,0); (x.2.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def Sr (l : ℕ) : ℚ := S.sr l / 10^10
def sib (l : ℕ) : ℚ := match l with | 3 => 1 | l => S.z (12+l)
def zT (l : ℕ) : ℚ := S.z (4+l)
def zC (l : ℕ) : ℚ := S.z (8+l)
def rate (i : ℕ) : ℚ := 1/2^(S.bits i) + (S.q i / 10^7)^14
def f (l : ℕ) : ℚ := S.sib l * S.zC l * S.rate l
def Uq (j : ℕ) : ℚ := (S.U.getD j 0 : ℚ) / 10^6
def avg : ℚ := S.wt 0*S.z 1 + S.wt 1*S.z 2 + S.wt 2*S.z 3
def fresh (u : ℚ) : ℚ :=
  S.Sr 0*(S.Sr 1*S.zT 0*(S.Sr 2*S.zT 1*(S.Sr 3*S.zT 2*S.zT 3+S.f 3*u)+S.f 2*u)+S.f 1*u)+S.f 0*u
def reused (u : ℚ) : ℚ :=
  S.zC 0*(S.zC 1*(S.Sr 2*S.zT 1*(S.Sr 3*S.zT 2*S.zT 3+S.f 3*u)+S.f 2*u+S.sib 1*u)+S.sib 0*u)
def step (j : ℕ) (v u : ℚ) : ℚ :=
  S.zr*((1-S.acc)*v+S.acc*((j*(6/S.z3) : ℚ)*v+S.avg*S.fresh u+
    (j*(6/S.z3)*(6/S.z1)/512 : ℚ)*(S.z 15*S.reused u)))

/-- The power-row check of `ws_ok`. -/
def rowOK (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let d := x.2.2.2.1
  decide (0 < d ∧ 16*x.1*d ≤ (d*x.2.1 + x.2.2.1)*BUDGET_SIGN ∧ 2^x.2.2.1 * (10^12)^d ≤ x.2.2.2.2^d)

/-- What a sheet must satisfy. -/
def Valid : Prop :=
  (∀ j < 26, S.step j (S.Uq j) (S.Uq (j+1)) ≤ S.Uq j) ∧
  (∀ j ≤ 26, 1 ≤ S.Uq j) ∧
  S.z 0 * S.zr * S.Uq 0 < 2^16 ∧
  ZR ≤ S.zr ∧
  S.ws.length = 16 ∧
  S.ws.all rowOK = true ∧
  (S.ws.getD 0 (0,0,0,1,0)).1 ≤ BUDGET_SIGN

instance : Decidable S.Valid := by unfold Valid; infer_instance

/-- **The Boolean check.** -/
def check : Bool := decide S.Valid

/-- **Soundness of the check.** -/
theorem check_sound (h : S.check = true) : S.Valid := of_decide_eq_true h

def skipMass (j : ℕ) : ℚ := 1 - S.acc + S.acc * (j * (6 / S.z3) : ℚ)
def newBill (w : Width) (u : ℚ) : ℚ := S.acc * S.wt (widthIndex w) * S.z w.row * S.fresh u
def oldBill (j : ℕ) (u : ℚ) : ℚ :=
  S.acc * (j * (6 / S.z3) * (6 / S.z1) / 512 : ℚ) * (S.z 15 * S.reused u)

variable {H Ω : Type} [Fintype Ω]

/-- Disjoint frame contributions before charging the frame hash (NewRerun's `Law`). -/
structure Law (draw : Ω → Frame H) (j : ℕ) : Prop where
  skip : (𝔼 x, (draw x).skipped) ≤ (S.skipMass j : ℝ)
  newBound : ∀ w, (𝔼 x, (draw x).newCost w (S.Uq (j+1))) ≤
    (S.newBill w (S.Uq (j+1)) : ℝ)
  oldBound : (𝔼 x, (draw x).oldCost (S.Uq (j+1))) ≤ (S.oldBill j (S.Uq (j+1)) : ℝ)

omit [Fintype Ω] in
private theorem pay_mono (a : Attempt H) {u : H → ℝ} {b : ℝ}
    (hu : ∀ h, u h ≤ b) : a.pay u ≤ a.pay (fun _ => b) := by
  unfold Attempt.pay
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans rate_one) _)
  cases a.retry with
  | none => exact le_rfl
  | some h => exact hu h

omit [Fintype Ω] in
private theorem split_pay (x : Frame H) {v u : H → ℝ} {a b : ℝ}
    (hv : ∀ h, v h ≤ a) (hu : ∀ h, u h ≤ b) :
    x.pay v u ≤ x.skipped * a + x.newCost .w16 b + x.newCost .w32 b +
        x.newCost .w64 b + x.oldCost b := by
  cases x with
  | skip h => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using hv h
  | fresh w t =>
    cases w <;> simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using pay_mono t hu
  | old t => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using pay_mono t hu

private def combined (j : ℕ) (a b : ℚ) : ℚ :=
  S.skipMass j * a + S.newBill .w16 b + S.newBill .w32 b + S.newBill .w64 b + S.oldBill j b

private theorem combine (j : ℕ) (a b : ℚ) :
    S.zr * S.combined j a b = S.step j a b := by
  simp only [combined,skipMass,newBill,oldBill,step,avg,Width.row,widthIndex]
  ring

variable {S}

theorem Law.bound (hS : S.Valid) {draw : Ω → Frame H} {j : ℕ} (law : S.Law draw j) (hj : j < 26)
    {v u : H → ℝ} (hv : ∀ h, v h ≤ (S.Uq j : ℝ))
    (hu : ∀ h, u h ≤ (S.Uq (j+1) : ℝ)) :
    R * (𝔼 x, (draw x).pay v u) ≤ (S.Uq j : ℝ) := by
  have ha : 0 ≤ (S.Uq j : ℝ) := by exact_mod_cast zero_le_one.trans (hS.2.1 j hj.le)
  have e : (𝔼 x, (draw x).pay v u) ≤ (S.combined j (S.Uq j) (S.Uq (j+1)) : ℝ) := by
    refine (Finset.expect_le_expect (s := Finset.univ) fun x _ =>
      split_pay (draw x) hv hu).trans ?_
    rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,expect_add_distrib,←expect_mul]
    unfold combined
    rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right law.skip ha) (law.newBound .w16))
      (law.newBound .w32)) (law.newBound .w64)) law.oldBound
  by_cases c : 0 ≤ (S.combined j (S.Uq j) (S.Uq (j+1)) : ℝ)
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans rate_one)
      (e.trans (le_of_not_ge c))).trans ha
  have hR : R ≤ (S.zr : ℝ) :=
    Alias29.Signing.rate_le.trans (by exact_mod_cast hS.2.2.2.1)
  refine (mul_le_mul_of_nonneg_left e (zero_le_one.trans rate_one)).trans ?_
  refine (mul_le_mul_of_nonneg_right hR c).trans ?_
  rw [← Rat.cast_mul, S.combine]
  exact Rat.cast_le.mpr (hS.1 j hj)

theorem run_le (hS : S.Valid) (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → S.Law (draw n j h) j)
    (n j : ℕ) (hj : j ≤ 26) (h : H) : run draw n j h ≤ (S.Uq j : ℝ) := by
  induction n generalizing j h with
  | zero => simpa [run] using (Rat.cast_le (K := ℝ)).mpr (hS.2.1 j hj)
  | succ n ih =>
    rw [run]
    split
    · rename_i lt
      exact (law n j h lt).bound hS lt (ih j hj) (ih _ lt)
    · simpa using (Rat.cast_le (K := ℝ)).mpr (hS.2.1 j hj)

theorem moment (hS : S.Valid) (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → S.Law (draw n j h) j)
    (n : ℕ) (h : H) {top : ℝ} (ht : 0 ≤ top) (htop : top ≤ (S.z 0 : ℝ)) :
    top * R * run draw n 0 h < (2 : ℝ)^16 := by
  have hr := zero_le_one.trans rate_one
  have hU : 0 ≤ (S.Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (hS.2.1 0 (by decide))
  have hR : R ≤ (S.zr : ℝ) :=
    Alias29.Signing.rate_le.trans (by exact_mod_cast hS.2.2.2.1)
  refine (mul_le_mul_of_nonneg_left (run_le hS draw law n 0 (by decide) h)
    (mul_nonneg ht hr)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul htop hR hr (ht.trans htop)) hU).trans_lt ?_
  exact_mod_cast hS.2.2.1

/-- The power rows bound the charges (NewTariff's `row_bound`). -/
theorem row_bound (hS : S.Valid) (i : ℕ) (hi : i < 16) :
    R ^ (S.ws.getD i (0,0,0,1,0)).1 ≤ (S.z i : ℝ) := by
  have hl : i < S.ws.length := by rw [hS.2.2.2.2.1]; exact hi
  have h := List.all_eq_true.mp hS.2.2.2.2.2.1 (S.ws.getD i (0,0,0,1,0)) (by
    rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  obtain ⟨hd,he,hp⟩ := of_decide_eq_true h
  have g := Alias29.Signing.grid hd he hp
  unfold z
  push_cast
  exact g

/-- **The remaining-budget bound** (NewRerun's `remaining`, with `a₀` the first row's exponent). -/
theorem remaining (hS : S.Valid) (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → S.Law (draw n j h) j)
    (n : ℕ) (h : H) :
    R * run draw n 0 h ≤ R ^ (BUDGET_SIGN - (S.ws.getD 0 (0,0,0,1,0)).1) := by
  set a₀ := (S.ws.getD 0 (0,0,0,1,0)).1 with ha₀
  have p := zero_lt_one.trans_le rate_one
  have bound := moment hS draw law n h (pow_nonneg p.le a₀) (row_bound hS 0 (by decide))
  apply le_of_mul_le_mul_left _ (pow_pos p a₀)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hS.2.2.2.2.2.2]
  refine bound.le.trans_eq ?_
  rw [R, Alias29.Signing.rate_pow, ← Real.rpow_natCast (2:ℝ) 16]
  norm_num [BUDGET_SIGN]

end Sheet
end
end Uniform2752.Service.TariffRerun
