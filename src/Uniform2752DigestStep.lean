import Uniform2752DigestRates
import Uniform2752StrictSheet
import Uniform2754CallsFrameModes

/-!
From the 2,752 message digest (`Uniform2752.Digest`, K = 5713, T = 75723) to the frame law
`Sheet.Law strict2752` of the strict sheet (`Uniform2752StrictSheet`). This is the 2,752 port of
the frame part of `Uniform2754CallsCensus` (`Mode`, `route`, `Plan.law`). The math is in
`docs/reduction/DigestStep2752.md`.

* `acc_eq`: the sheet's acceptance `acc2752` is the digest's `acceptance` (`29 * 197 = 5713`).
* `width_law`: `pr (selected mark (width = w)) = acc * wt w`, from `Uniform2752.Digest.law` and the
  2,754 `width_mass`. The two digests have the same `Place` and `rawMass`.
* `skipped`, `fresh`, `old`: the three mode probabilities against `skipMass`, `acc * wt`,
  `acc * (j * 6/Z3 * 6/Z1 / 512)`. They use `blocked_le` (`lastMax ≤ acc * 6/Z3`) and the suffix
  bound (`reuse ≤ acc * 36/(Z1 * Z3 * 512)`).
* `Plan.law`: `strict2752.Law p.frame j` for a plan whose past has `j` failures, given the
  per-attempt cost bounds `Plan.Budget` (fresh: `z w.row * fresh u`; old: `z 15 * reused u`).
* `remaining_of_plans`: the strict run leaves `R^3349798`, for plans at every level with those
  budgets (`Strict2752.remaining`).

Hypotheses that remain: `Plan.Budget` (the 2,752 per-attempt call charges), and that the signer's
frame is `Plan.frame` (the signer image follows `Uniform2752.Digest.pick`/`select`). See
`docs/reduction/DigestStep2752.md` section 3.
-/
set_option autoImplicit false

namespace Uniform2752.DigestStep
open Uniform2752.Digest (Place Mark pick selected mass chance copies acceptance lastMax reuse
  law accepted suffix excludes blocked used blocked_le)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Retry (Frame Attempt widthIndex)
open Uniform2754.Calls.Digest (Mode width width_mass)
open Uniform2752.Service.TariffRerun (Sheet)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

/-! ### The sheet's acceptance and weights -/

theorem acc_nat : 2^Alt131.RAW * Alt131.base * 255^12 * (Alt131.Q2 * 5713) =
    512 * (512 * (29 * 4992 * 2160)) * copies := by decide +kernel

theorem acc_eq : strict2752.acc = acceptance := by
  show ((2^Alt131.RAW * Alt131.base * 255^12 * (Alt131.Q2 * 5713) : ℕ) : ℚ) / 2^256 =
    ((512 * (512 * (29 * 4992 * 2160)) * copies : ℕ) : ℚ) / 2^256
  rw [acc_nat]

theorem mass_eq (P : Place → Prop) : mass P = Uniform2754.Calls.Digest.mass P := rfl

theorem width_law (mark : Mark) (w : Width) :
    pr (selected mark (fun s => width s = w)) =
      ((acceptance * strict2752.wt (widthIndex w) : ℚ) : ℝ) := by
  rw [law, mass_eq, width_mass]
  congr 1
  cases w <;> decide +kernel

/-! ### Modes of one frame -/

def route (fs : History Place) : Option Place → Mode
  | none => .skip
  | some s =>
    if blocked fs s then .skip else
    if used fs s then .old else .fresh (width s)

variable (mark : Mark) (fs : History Place)

def mode (a : BitVec 256) : Mode := route fs (pick mark a)

theorem skip_cases (a : BitVec 256) : mode mark fs a = .skip ↔
    ¬ selected mark (fun _ => True) a ∨ selected mark (blocked fs) a := by
  unfold mode selected
  cases pick mark a with
  | none => simp [route]
  | some s => by_cases h : blocked fs s <;> by_cases k : used fs s <;> simp [route,h,k]

theorem new_cases (a : BitVec 256) (w : Width) : mode mark fs a = .fresh w ↔
    selected mark (fun s => ¬ blocked fs s ∧ ¬ used fs s ∧ width s = w) a := by
  unfold mode selected
  cases pick mark a with
  | none => simp [route]
  | some s => by_cases h : blocked fs s <;> by_cases k : used fs s <;> simp [route,h,k]

theorem old_cases (a : BitVec 256) : mode mark fs a = .old ↔
    selected mark (fun s => ¬ blocked fs s ∧ used fs s) a := by
  unfold mode selected
  cases pick mark a with
  | none => simp [route]
  | some s => by_cases h : blocked fs s <;> by_cases k : used fs s <;> simp [route,h,k]

/-! ### The three mode probabilities -/

theorem last_cap : lastMax ≤ strict2752.acc * (6 / (strict2752.z3 : ℚ)) := by
  rw [acc_eq]; decide +kernel

theorem reuse_cap :
    reuse ≤ strict2752.acc * (6 / (strict2752.z3 : ℚ) * (6 / (strict2752.z1 : ℚ)) / 512) := by
  rw [acc_eq]; decide +kernel

theorem skipped : pr (fun a => mode mark fs a = .skip) ≤
    (strict2752.skipMass fs.length : ℝ) := by
  have neg (P : BitVec 256 → Prop) : pr (fun a => ¬P a) = 1 - pr P := by
    rw [eq_sub_iff_add_eq,pr,pr,←expect_add_distrib]
    calc
      _ = 𝔼 _ : BitVec 256, (1 : ℝ) := by
        refine expect_congr rfl fun a _ => ?_
        by_cases e : P a <;> simp [e]
      _ = 1 := by simp
  have key : 1 - acceptance + (fs.length * lastMax : ℚ) ≤ strict2752.skipMass fs.length := by
    have h := mul_le_mul_of_nonneg_left last_cap (Nat.cast_nonneg (α := ℚ) fs.length)
    have e : strict2752.skipMass fs.length =
        1 - strict2752.acc + (fs.length : ℚ) * (strict2752.acc * (6 / (strict2752.z3 : ℚ))) := by
      unfold Sheet.skipMass; ring
    rw [e, ← acc_eq]
    linarith
  rw [pr_congr (skip_cases mark fs)]
  refine (pr_or _ _).trans ?_
  rw [neg, accepted]
  refine (add_le_add le_rfl (blocked_le mark fs)).trans ?_
  have k := Rat.cast_le (K := ℝ) |>.mpr key
  push_cast at k ⊢
  linarith

theorem fresh (w : Width) : pr (fun a => mode mark fs a = .fresh w) ≤
    ((strict2752.acc * strict2752.wt (widthIndex w) : ℚ) : ℝ) := by
  rw [acc_eq, ← width_law mark w]
  refine pr_mono fun a h => ?_
  obtain ⟨s,e,_,_,hw⟩ := (new_cases mark fs a w).mp h
  exact ⟨s,e,hw⟩

private theorem union (P : Place × Uniform2754.Calls.Digest.Stage → Place → Prop) (b : ℚ)
    (h : ∀ f, pr (selected mark (P f)) ≤ (b : ℝ)) :
    pr (selected mark (fun s => ∃ f ∈ fs, P f s)) ≤ ((fs.length * b : ℚ) : ℝ) := by
  let event (i : Fin fs.length) := selected mark (P (fs.get i))
  refine (pr_mono (Q := fun a => ∃ i ∈ univ, event i a) ?_).trans ?_
  · rintro a ⟨s,e,f,hf,g⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact ⟨i,mem_univ _,s,e,g⟩
  · simpa only [card_univ, Fintype.card_fin, Rat.cast_mul, Rat.cast_natCast] using
      pr_exists univ event b (fun _ _ => h _)

theorem used_le : pr (selected mark (used fs)) ≤ ((fs.length * reuse : ℚ) : ℝ) := by
  refine union mark fs (fun f s => s.2 = f.1.2) reuse fun f => ?_
  rw [suffix]
  apply Rat.cast_le.mpr
  unfold Alias29.multiplicity
  split_ifs <;> decide +kernel

theorem old : pr (fun a => mode mark fs a = .old) ≤
    ((strict2752.acc * (fs.length * (6 / strict2752.z3) * (6 / strict2752.z1) / 512) : ℚ) : ℝ) := by
  refine (pr_mono ?_).trans ((used_le mark fs).trans ?_)
  · intro a h
    obtain ⟨s,e,_,hu⟩ := (old_cases mark fs a).mp h
    exact ⟨s,e,hu⟩
  · apply Rat.cast_le.mpr
    calc (fs.length : ℚ) * reuse
        ≤ fs.length * (strict2752.acc * (6 / (strict2752.z3 : ℚ) * (6 / (strict2752.z1 : ℚ)) / 512)) :=
          mul_le_mul_of_nonneg_left reuse_cap (Nat.cast_nonneg _)
      _ = _ := by ring

#print axioms acc_eq
#print axioms width_law
#print axioms skipped
#print axioms fresh
#print axioms old

/-! ### From per-attempt costs to the frame law -/

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω]

structure Plan (H Ω : Type) where
  mark : Mark
  past : History Place
  skip : BitVec 256 → H
  play : BitVec 256 → Ω → Attempt H

namespace Plan
variable (p : Plan H Ω)

def frame (a : BitVec 256 × Ω) : Frame H :=
  match mode p.mark p.past a.1 with
  | .skip => .skip (p.skip a.1)
  | .fresh w => .fresh w (p.play a.1 a.2)
  | .old => .old (p.play a.1 a.2)

def cost (u : ℚ) (a : BitVec 256) := 𝔼 x, (p.play a x).pay (fun _ => u)

/-- The per-attempt cost bounds at the next level `u`, as in the 2,754 census. -/
structure Budget (u : ℚ) : Prop where
  fresh : ∀ a w, mode p.mark p.past a = .fresh w →
    p.cost u a ≤ ((strict2752.z w.row * strict2752.fresh u : ℚ) : ℝ)
  old : ∀ a, mode p.mark p.past a = .old →
    p.cost u a ≤ ((strict2752.z 15 * strict2752.reused u : ℚ) : ℝ)

theorem skip_eq : (𝔼 a, (p.frame a).skipped) = pr (fun a => mode p.mark p.past a = .skip) := by
  rw [ex_prod,pr]
  apply expect_congr rfl
  intro a _
  cases e : mode p.mark p.past a <;> simp [frame,e,Frame.skipped]

omit [Nonempty Ω] in
private theorem avg (u : ℚ) (kind : Mode) (g : Frame H → ℝ) (b : ℝ)
    (law : ∀ a x, g (p.frame (a,x)) =
      if mode p.mark p.past a = kind then (p.play a x).pay (fun _ => u) else 0)
    (h : ∀ a, mode p.mark p.past a = kind → p.cost u a ≤ b) :
    (𝔼 a, g (p.frame a)) ≤ pr (fun a => mode p.mark p.past a = kind) * b := by
  rw [ex_prod,pr,expect_mul]
  refine expect_le_expect fun a _ => ?_
  by_cases e : mode p.mark p.past a = kind
  · simpa only [law,if_pos e,one_mul,cost] using h a e
  · simp [law,e]

private theorem signs (j : ℕ) (hj : j < 26) :
    (∀ w : Width, 0 ≤ strict2752.z w.row * strict2752.fresh (strict2752.Uq (j+1))) ∧
      0 ≤ strict2752.z 15 * strict2752.reused (strict2752.Uq (j+1)) := by
  constructor
  · intro w
    cases w <;> revert j <;> decide +kernel
  · revert j
    decide +kernel

theorem law {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (h : p.Budget (strict2752.Uq (j+1))) : strict2752.Law p.frame j := by
  subst j
  constructor
  · rw [skip_eq]
    exact skipped p.mark p.past
  · intro w
    refine (p.avg (strict2752.Uq (p.past.length+1)) (.fresh w)
      (fun y => y.newCost w (strict2752.Uq (p.past.length+1))) _ ?_ (fun a => h.fresh a w)).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [frame,e,Frame.newCost]
    · have e : strict2752.newBill w (strict2752.Uq (p.past.length+1)) =
          (strict2752.acc * strict2752.wt (widthIndex w)) *
            (strict2752.z w.row * strict2752.fresh (strict2752.Uq (p.past.length+1))) := by
        unfold Sheet.newBill; ring
      rw [e]
      convert mul_le_mul_of_nonneg_right (fresh p.mark p.past w)
        (Rat.cast_nonneg.mpr ((signs _ hj).1 w)) using 1
      push_cast; ring
  · refine (p.avg (strict2752.Uq (p.past.length+1)) .old
      (fun y => y.oldCost (strict2752.Uq (p.past.length+1))) _ ?_ h.old).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [frame,e,Frame.oldCost]
    · rw [Sheet.oldBill]
      convert mul_le_mul_of_nonneg_right (old p.mark p.past)
        (Rat.cast_nonneg.mpr (signs _ hj).2) using 1
      push_cast; ring

#print axioms law
end Plan

/-- The strict run leaves `R^3349798` of the signing budget, for plans at every level whose past
has `j` failures and whose attempts meet `Budget`. -/
theorem remaining_of_plans (plans : ℕ → ℕ → H → Plan H Ω)
    (len : ∀ n j h, (plans n j h).past.length = j)
    (budget : ∀ n j h, j < 26 → (plans n j h).Budget (strict2752.Uq (j+1))) (n : ℕ) (h : H) :
    Uniform2754.Calls.R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      Uniform2754.Calls.R ^ (3349798:ℕ) :=
  Uniform2752.Service.TariffRerun.Strict2752.remaining _
    (fun n j h hj => (plans n j h).law hj (len n j h) (budget n j h hj)) n h

#print axioms remaining_of_plans

end
end Uniform2752.DigestStep
