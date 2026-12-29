import Uniform2752PhysPick
import Uniform2752DigestStep
import Uniform2752PhysPlan
import Uniform2752PhysRedesign

/-!
The redesign's selector (`docs/reduction/FSOwnerImage2752.md` §2, `FSOwnerPrefix2752.md` "Pair mass
and exact exclusions") over the 2,752 digest, and the selector interface `PhysPlan.Selector` for it.

* `excluded fs s`: some earlier failure `f` has `addr f.2 s = addr f.2 f.1`, with `addr` the
  projection to `d`, `(c,d)`, `(b,c,d)`, `p` at third, second, first, owner (`excluded_iff` of §2).
* `stratum fs s`: `0` if an earlier record shares `(b,c,d)`, else `1` if it shares `(c,d)`, else
  `2` if it shares `d`, else none (fresh).
* `kind mark fs a`: skip if `pick` gives nothing or an excluded place, else fresh or shared at its
  stratum, at the place's width.
* `pair`, `pair_le`: the `(c,d)` mass is `1/512` of the last-coordinate mass.
* `skip_le`, `fresh_le`, `shared_le`: the three mode probabilities.
* `selector`: a plan with this `kind` meets `Selector physRedesign p fs.length`.
-/
set_option autoImplicit false

namespace Uniform2752.PhysSelect
open Uniform2752.Digest (Place Mark pick selected mass chance acceptance lastMax reuse law accepted
  suffix last_bounds)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2754.Calls.Digest (Stage width)
open Uniform2752.PhysPlan (Kind Plan Selector)
open Uniform2752.PhysSheet (Phys mStrat)
open Uniform2752.PhysRedesign (physRedesign)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Alias29 (S0 S1 S2 S3 rawMass multiplicity)
open Alias29.U2754.Digest (X)
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable (mark : Mark) (fs : History Place)

/-! ### The pair mass -/

theorem pair (q : S2 X) : pr (selected mark (fun s => s.2.2 = q)) =
    (chance (512 * (if q.2.val < 312 then 741440 else 813696)) : ℝ) := by
  have row : (∑ x : Fin 992, multiplicity x q.2) =
      if q.2.val < 312 then 741440 else 813696 := by
    refine (Alias29.row_sum id q.2).trans ?_
    split <;> decide
  have e : mass (fun s => s.2.2 = q) = 512 * ∑ b : Fin 992, multiplicity b q.2 := by
    unfold mass
    rw [Fintype.sum_prod_type]
    rw [show (512 * ∑ b : Fin 992, multiplicity b q.2) =
      ∑ _a : X, ∑ b : Fin 992, multiplicity b q.2 by simp [X]]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    simp only [rawMass]
    exact (Finset.sum_eq_single_of_mem q (mem_univ _) (fun y _ hy => if_neg hy)).trans (if_pos rfl)
  rw [law, e, row]

theorem pair_le (q : S2 X) :
    pr (selected mark (fun s => s.2.2 = q)) ≤ (chance (512 * 813696) : ℝ) := by
  rw [pair]
  apply Rat.cast_le.mpr
  split <;> decide +kernel

private theorem union (P : Place × Stage → Place → Prop) (b : ℚ)
    (h : ∀ f, pr (selected mark (P f)) ≤ (b : ℝ)) :
    pr (selected mark (fun s => ∃ f ∈ fs, P f s)) ≤ ((fs.length * b : ℚ) : ℝ) := by
  let event (i : Fin fs.length) := selected mark (P (fs.get i))
  refine (pr_mono (Q := fun a => ∃ i ∈ univ, event i a) ?_).trans ?_
  · rintro a ⟨s,e,f,hf,g⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact ⟨i,mem_univ _,s,e,g⟩
  · simpa only [card_univ, Fintype.card_fin, Rat.cast_mul, Rat.cast_natCast] using
      pr_exists univ event b (fun _ _ => h _)

theorem addr_last {st : Stage} {s t : Place} (h : addrEq st s t) : s.2.2.2 = t.2.2.2 := by
  cases st with
  | third => exact h
  | second => exact congrArg Prod.snd h
  | first => exact congrArg (fun x => x.2.2) h
  | owner => exact congrArg (fun x => x.2.2.2) h

theorem excluded_le : pr (selected mark (excluded fs)) ≤ ((fs.length * lastMax : ℚ) : ℝ) := by
  refine union mark fs (fun f s => addrEq f.2 s f.1) lastMax fun f => ?_
  refine (pr_mono (Q := selected mark (fun s => s.2.2.2 = f.1.2.2.2)) ?_).trans
    (last_bounds mark _).2
  rintro a ⟨s,e,g⟩
  exact ⟨s,e,addr_last g⟩

/-! ### The three mode probabilities -/

theorem skip_le : pr (fun a => kind mark fs a = .skip) ≤
    ((1 - acceptance + fs.length * lastMax : ℚ) : ℝ) := by
  have neg (P : BitVec 256 → Prop) : pr (fun a => ¬P a) = 1 - pr P := by
    rw [eq_sub_iff_add_eq,pr,pr,←expect_add_distrib]
    calc
      _ = 𝔼 _ : BitVec 256, (1 : ℝ) := by
        refine expect_congr rfl fun a _ => ?_
        by_cases e : P a <;> simp [e]
      _ = 1 := by simp
  have cases : ∀ a, kind mark fs a = .skip →
      ¬ selected mark (fun _ => True) a ∨ selected mark (excluded fs) a := by
    intro a h
    unfold kind at h
    cases e : pick mark a with
    | none => exact .inl fun ⟨s,k,_⟩ => by rw [e] at k; cases k
    | some s =>
      rw [e] at h
      dsimp only at h
      unfold kindOf at h
      by_cases x : excluded fs s
      · exact .inr ⟨s,e,x⟩
      · rw [if_neg x] at h
        cases st : stratum fs s <;> rw [st] at h <;> cases h
  refine (pr_mono cases).trans ((pr_or _ _).trans ?_)
  rw [neg, accepted]
  have := excluded_le mark fs
  push_cast at this ⊢
  linarith

theorem fresh_le (w : Width) : pr (fun a => kind mark fs a = .fresh w) ≤
    ((acceptance * strict2752.wt (widthIndex w) : ℚ) : ℝ) := by
  rw [← Uniform2752.DigestStep.width_law mark w]
  apply pr_mono
  intro a h
  unfold kind at h
  cases e : pick mark a with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    dsimp only at h
    unfold kindOf at h
    by_cases x : excluded fs s
    · rw [if_pos x] at h; cases h
    · rw [if_neg x] at h
      cases st : stratum fs s with
      | none => rw [st] at h; cases h; exact ⟨s,e,rfl⟩
      | some i => rw [st] at h; cases h

/-- The stratum event at `i`. -/
def shares : ℕ → Place × Stage → Place → Prop
  | 0, f, s => s.2 = f.1.2
  | 1, f, s => s.2.2 = f.1.2.2
  | _, f, s => s.2.2.2 = f.1.2.2.2

theorem stratum_shares {s : Place} {i : ℕ} (h : stratum fs s = some i) :
    i < 3 ∧ ∃ f ∈ fs, shares i f s := by
  unfold stratum at h
  split_ifs at h with h0 h1 h2 <;> cases h
  · exact ⟨by decide, h0⟩
  · exact ⟨by decide, h1⟩
  · exact ⟨by decide, h2⟩

theorem kind_shared {a : BitVec 256} {i : ℕ} {w : Width} (h : kind mark fs a = .shared i w) :
    i < 3 ∧ selected mark (fun s => ∃ f ∈ fs, shares i f s) a := by
  unfold kind at h
  cases e : pick mark a with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    dsimp only at h
    unfold kindOf at h
    by_cases x : excluded fs s
    · rw [if_pos x] at h; cases h
    · rw [if_neg x] at h
      cases st : stratum fs s with
      | none => rw [st] at h; cases h
      | some k =>
        rw [st] at h
        cases h
        obtain ⟨hk, f, hf, g⟩ := stratum_shares fs st
        exact ⟨hk, s, e, f, hf, g⟩

/-- The stratum masses: `(b,c,d)` is `reuse`, `(c,d)` the pair mass, `d` the last mass. -/
def strat : ℕ → ℚ
  | 0 => reuse
  | 1 => chance (512 * 813696)
  | _ => lastMax

theorem shares_le (i : ℕ) (f : Place × Stage) :
    pr (selected mark (shares i f)) ≤ (strat i : ℝ) := by
  match i with
  | 0 =>
    show pr (selected mark (fun s => s.2 = f.1.2)) ≤ _
    rw [suffix]
    apply Rat.cast_le.mpr
    unfold Alias29.multiplicity
    split_ifs <;> decide +kernel
  | 1 => exact pair_le mark f.1.2.2
  | k+2 => exact (last_bounds mark _).2

theorem shared_le (i : ℕ) : pr (fun a => ∃ w, kind mark fs a = .shared i w) ≤
    ((fs.length * strat i : ℚ) : ℝ) := by
  refine (pr_mono ?_).trans (union mark fs (shares i) (strat i) (shares_le mark i))
  rintro a ⟨w, h⟩
  exact (kind_shared mark fs h).2

/-! ### The selector interface -/

theorem nums : lastMax ≤ acceptance * (1/360) ∧ reuse ≤ acceptance * mStrat 0 ∧
    chance (512 * 813696) ≤ acceptance * mStrat 1 ∧ lastMax ≤ acceptance * mStrat 2 := by
  decide +kernel

theorem strat_le (i : ℕ) : strat i ≤ acceptance * mStrat i := by
  match i with
  | 0 => exact nums.2.1
  | 1 => exact nums.2.2.1
  | k+2 => exact nums.2.2.2

/-- **The selector interface holds** for the redesign's selector at level `fs.length`. -/
theorem selector {H Ω : Type} [Fintype Ω] (p : Plan H Ω) (hk : p.kind = kind mark fs) :
    Selector physRedesign p fs.length := by
  have acc : physRedesign.S.acc = acceptance := Uniform2752.DigestStep.acc_eq
  obtain ⟨k, sk, pl⟩ := p
  dsimp only at hk
  subst hk
  constructor
  · refine (skip_le mark fs).trans (Rat.cast_le.mpr ?_)
    unfold Phys.skipMass
    rw [acc]
    have := mul_le_mul_of_nonneg_left nums.1 (Nat.cast_nonneg (α := ℚ) fs.length)
    linarith
  · intro w
    rw [acc]
    exact fresh_le mark fs w
  · intro i hi
    refine (shared_le mark fs i).trans (Rat.cast_le.mpr ?_)
    rw [acc]
    exact mul_le_mul_of_nonneg_left (strat_le i) (Nat.cast_nonneg _)
  · intro a i w h
    exact (kind_shared mark fs h).1

#print axioms pair
#print axioms skip_le
#print axioms fresh_le
#print axioms shared_le
#print axioms selector

end
end Uniform2752.PhysSelect
