import Uniform2752DigestCensus
import Uniform2752Loop

/-! Section 3.2. Exclude the upper suffixes of failed selections
as in the public 2,753 route. Bound non-skip and reuse separately.
A visit may still fail. Its retry probability needs its own average. -/
namespace Uniform2752.Digest
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open ShrincsGolfCandidate.Match Finset
set_option autoImplicit false
set_option maxHeartbeats 550000

def excludes (f : Place × Stage) (s : Place) : Prop :=
  match f.2 with
  | .second => s.2.2 = f.1.2.2
  | .third => s.2.2.2 = f.1.2.2.2
  | _ => False

def blocked (fs : History Place) (s : Place) := ∃ f ∈ fs, excludes f s
def used (fs : History Place) (s : Place) := ∃ f ∈ fs, s.2 = f.1.2

instance (f : Place × Stage) (s : Place) : Decidable (excludes f s) := by
  unfold excludes
  split <;> infer_instance

instance (fs : History Place) (s : Place) : Decidable (blocked fs s) := by
  unfold blocked
  infer_instance

def select (mark : Mark) (fs : History Place) (a : BitVec 256) : Option Place :=
  match pick mark a with
  | none => none
  | some s => if blocked fs s then none else some s

open scoped Classical
noncomputable section

def floor (j : ℕ) : ℚ := acceptance - j * lastMax

/-- At 25 failures the exact last-coordinate cost still gives more
than 1.23456 × 10⁻⁵. -/
theorem floors :
    1/120000 ≤ (1/81920 : ℚ) ∧ (1/81920 : ℚ) ≤ 123456/10^10 ∧
    123456/10^10 ≤ floor 25 := by decide +kernel

theorem caps : acceptance ≤ 1320465/10^11 ∧ reuse ≤ 683/10^16 := by decide +kernel

theorem floor_le {j : ℕ} (hj : j < 26) : 123456/10^10 ≤ floor j := by
  refine floors.2.2.trans (sub_le_sub_left ?_ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hj)
    (by decide +kernel : 0 ≤ lastMax)

theorem skip_cap {j : ℕ} (hj : j < 26) : 1 - floor j ≤ 1 - 1/81920 :=
  sub_le_sub_left (floors.2.1.trans (floor_le hj)) _

variable (mark : Mark) (fs : History Place)

theorem select_iff (a : BitVec 256) (s : Place) :
    select mark fs a = some s ↔ pick mark a = some s ∧ ¬ blocked fs s := by
  unfold select
  cases pick mark a with
  | none => simp
  | some t => by_cases h : blocked fs t <;> simp [h] <;> grind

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

/-- Even a second-stage exclusion fixes the last coordinate. Repeated
exclusions only make this union bound looser. -/
theorem blocked_le : pr (selected mark (blocked fs)) ≤ ((fs.length * lastMax : ℚ) : ℝ) := by
  refine union mark fs excludes lastMax fun f => ?_
  refine (pr_mono (Q := selected mark (fun s => s.2.2.2 = f.1.2.2.2)) ?_).trans ?_
  · rintro a ⟨s,e,g⟩
    refine ⟨s,e,?_⟩
    unfold excludes at g
    split at g
    · exact congrArg Prod.snd g
    · exact g
    · contradiction
  · exact (last_bounds mark _).2

theorem non_skip : (floor fs.length : ℝ) ≤ pr (fun a => ∃ s, select mark fs a = some s) := by
  rw [floor, Rat.cast_sub, ← accepted mark, sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl (blocked_le mark fs))
  refine (pr_mono ?_).trans (pr_or _ _)
  rintro a ⟨s,e,_⟩
  by_cases b : blocked fs s
  · exact .inr ⟨s,e,b⟩
  · exact .inl ⟨s,(select_iff mark fs a s).mpr ⟨e,b⟩⟩

theorem acceptance_le : pr (fun a => ∃ s, select mark fs a = some s) ≤
    ((1320465/10^11 : ℚ) : ℝ) := by
  refine le_trans ?_ (Rat.cast_le.mpr caps.1)
  rw [← accepted mark]
  apply pr_mono
  rintro a ⟨s,h⟩
  exact ⟨s,((select_iff mark fs a s).mp h).1,trivial⟩

theorem reuse_le : pr (fun a => ∃ s, select mark fs a = some s ∧ used fs s) ≤
    ((fs.length * (683/10^16) : ℚ) : ℝ) := by
  refine le_trans ?_ (Rat.cast_le.mpr (mul_le_mul_of_nonneg_left caps.2
    (Nat.cast_nonneg fs.length)))
  refine le_trans ?_ (union mark fs (fun f s => s.2 = f.1.2) reuse ?_)
  · apply pr_mono
    rintro a ⟨s,h,u⟩
    exact ⟨s,((select_iff mark fs a s).mp h).1,u⟩
  · intro f
    rw [suffix]
    apply Rat.cast_le.mpr
    unfold Alias29.multiplicity
    split_ifs <;> decide +kernel

#print axioms floors
#print axioms caps
#print axioms skip_cap
#print axioms floor_le
#print axioms select_iff
#print axioms blocked_le
#print axioms non_skip
#print axioms acceptance_le
#print axioms reuse_le
end
end Uniform2752.Digest
