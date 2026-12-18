import Alias29SearchMoment
namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alt131
set_option maxHeartbeats 1200000
noncomputable section

def hit (i : ℕ) : ℚ := (KH*NS (layer i) : ℕ)/(Tt:ℚ)
def baseMiss (i : ℕ) : ℕ := S - (KH*NS (layer i) * S / Tt)
def miss (i : ℕ) : ℚ := (pwU (baseMiss i) 22 (target i) : ℚ)/S

theorem miss_check : ∀ i < 7, i ≠ 3 →
    0 ≤ hit i ∧ hit i ≤ 1 ∧ (1-hit i)*S ≤ baseMiss i ∧ target i < 2^22 ∧
    quant i + 1/2^86 + miss i ≤ (1:ℚ)/2^(B (layer i)) ∧
    pL (layer i) ≤ 1/(2^(B (layer i))-1) := by decide +kernel

theorem miss_le (i : ℕ) (hi : i < 7) (nt : i ≠ 3) :
    (1-(hit i:ℝ))^(tr i).cap ≤ (miss i : ℝ) := by
  obtain ⟨_,h1,hb,ht,_⟩ := miss_check i hi nt
  rw [(checked i hi).2.2]
  have h := (Rat.cast_le (K:=ℝ)).mpr hb
  push_cast at h
  unfold miss
  push_cast
  rw [le_div_iff₀ S_pos]
  exact pwU_ge (sub_nonneg.mpr (by exact_mod_cast h1)) h 22 _ ht

theorem miss_independent {ι : Type} [Fintype ι] [DecidableEq ι] (A : Ans → Bool)
    {x : ℝ} (h : (𝔼 v, if A v then (1:ℝ) else 0) = x) (T : Finset ι) :
    pr (fun f : ι → Ans => ∀ a ∈ T, A (f a) ≠ true) = (1-x)^T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [pr]
  | @insert a T ha ih =>
    let H := fun f : ι → Ans => if ∀ b ∈ T, A (f b) ≠ true then (1:ℝ) else 0
    have hm : ∀ f v, H (Function.update f a v) = H f := by
      intro f v
      have e : (∀ b ∈ T, A (Function.update f a v b) ≠ true) ↔ (∀ b ∈ T, A (f b) ≠ true) :=
        forall_congr' fun b => forall_congr' fun hb => by
          rw [Function.update_of_ne (show b ≠ a by intro e;subst b;contradiction)]
      simp only [H,e]
    have hp : (𝔼 v, (1 - (if A v then (1:ℝ) else 0))) = 1-x := by
      rw [expect_sub_distrib,Fintype.expect_const,h]
    rw [card_insert_of_notMem ha,pow_succ',← ih,← hp]
    have he := (ex_coord a (fun v => 1-(if A v then (1:ℝ) else 0)) H hm)
    refine Eq.trans ?_ (he.trans (congrArg (fun w => (𝔼 v, (1 - (if A v then (1:ℝ) else 0))) * w) ?_))
    all_goals unfold pr
    all_goals refine expect_congr rfl fun f _ => ?_
    · by_cases t : A (f a) = true <;> simp [t,H]
    · by_cases w : ∀ b ∈ T, A (f b) ≠ true <;> simp [w,H]

/-- Reject only if the matched list is too short, or every distinct
available root input fails the independent predicate. -/
def failed (D : Scan merkleNodeOf rsd) (A : Ans → Bool) (i : ℕ) (o : Space (tr i)) :=
  ¬ Fulln D (tr i) o.1 ∨ ∀ a ∈ D.I (tr i) o.1, A (o.2 a) ≠ true

theorem failed_le (D : Scan merkleNodeOf rsd) {A : Ans → Bool} (i : ℕ)
    (hi : i < 7) (nt : i ≠ 3) (ha : Hit i A) :
    pr (failed D A i) ≤ (1:ℝ)/2^(B (layer i)) := by
  classical
  obtain ⟨h0,h1,_,_,bound,_⟩ := miss_check i hi nt
  have e : (𝔼 v, if A v then (1:ℝ) else 0) = (hit i:ℝ) := by
    unfold hit; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]; exact ha
  let lost (o : Space (tr i)) := ¬ Fulln D (tr i) o.1
  let rejected (o : Space (tr i)) := Fulln D (tr i) o.1 ∧ ∀ a ∈ D.I (tr i) o.1, A (o.2 a) ≠ true
  have hL : pr lost ≤ (quant i : ℝ) := by
    unfold lost;rw [pr_fst (fun o => ¬ Fulln D (tr i) o)];exact scan_failure D i hi
  have hR : pr rejected ≤ (miss i : ℝ) := by
    refine pr_prod_le rejected _ fun o => ?_
    by_cases h : Fulln D (tr i) o
    · simp only [rejected,h,true_and]
      rw [miss_independent A e]
      exact (pow_le_pow_of_le_one (sub_nonneg.mpr (by exact_mod_cast h1))
        (sub_le_self _ (by exact_mod_cast h0)) (Fulln.card D h)).trans (miss_le i hi nt)
    · simp only [rejected,h,false_and]
      simp [pr,miss]; positivity
  have u : pr (failed D A i) ≤ pr (fun o => lost o ∨ rejected o) :=
    pr_mono (by unfold failed lost rejected; intro o;tauto)
  have num : quant i + miss i ≤ (1:ℚ)/2^(B (layer i)) := by linarith
  exact (u.trans ((pr_or _ _).trans (add_le_add hL hR))).trans (by have n := (Rat.cast_le (K:=ℝ)).mpr num; push_cast at n; exact n)

#print axioms failed_le
end
end Alias29.SearchCost
