import Alias29Refusal
namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alt131
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
noncomputable section

def allHit (i : ℕ) : ℚ := (KH * NX (layer i) : ℕ)/(Tt:ℚ)
def skip (i : ℕ) : ℚ := q (layer i) / 10^7
def offer (i t : ℕ) := gate (layer i) t (range (NX (layer i)))

theorem offer_check : ∀ i < 7, allHit i ≤ 1 ∧ hit i ≤ allHit i ∧ 0 ≤ skip i ∧
    allHit i - hit i ≤ allHit i * skip i ∧
    pL (layer i) = 1/2^(B (layer i)) + skip i ^ 14 := by decide +kernel

theorem offer_mean {i t : ℕ} (hi : i < 7) (ht : t < CT (layer i)) :
    (𝔼 v, bit (offer i t) v) = (allHit i : ℝ) := by
  unfold bit offer
  rw [gate_mean hi ht _ (fun _ h => mem_range.mp h),card_range]
  unfold allHit;push_cast;rfl

theorem offer_sub (i t : ℕ) (s : Finset ℕ) (v : Ans) : gate (layer i) t s v → offer i t v := by
  simp only [gate,offer,allowed,mem_range,decide_eq_true_eq]
  intro h
  exact ⟨h.1,h.2.1,Nat.mod_lt _ (by unfold NX;split <;> decide)⟩

def rejected (i t : ℕ) (s : Finset ℕ) (p : Space (tr i)) : Prop :=
  lost (gate (layer i) t s) (offer i t) p.2 (lst merkleNodeOf rsd (tr i) p.1) 14

def rootFail (i t : ℕ) (s : Finset ℕ) (p : Space (tr i)) : Prop :=
  ¬ Goodn merkleNodeOf rsd (tr i) p.1 ∨ rejected i t s p

theorem root_fail {i t : ℕ} (hi : i < 7) (nt : i ≠ 3) (ht : t < CT (layer i))
    (s : Finset ℕ) (h : Hit i (gate (layer i) t s)) :
    pr (rootFail i t s) ≤ (pL (layer i) : ℝ) := by
  classical
  obtain ⟨hy,hxy,hu,hb,pe⟩ := offer_check i hi
  obtain ⟨_,_,_,_,bound,_⟩ := miss_check i hi nt
  let E (p : Space (tr i)) := ¬ Goodn merkleNodeOf rsd (tr i) p.1
  have hE : pr E ≤ ((quant i + 1/2^86 : ℚ) : ℝ) := by
    unfold E;rw [pr_fst (fun o => ¬ Goodn merkleNodeOf rsd (tr i) o)]
    push_cast; exact lazy_failure i hi
  have hR : pr (fun p => ¬ E p ∧ rejected i t s p) ≤ (miss i : ℝ) + (skip i : ℝ)^14 := by
    refine pr_prod_le _ _ fun o => ?_
    by_cases g : Goodn merkleNodeOf rsd (tr i) o
    · simp only [E,g,not_true,not_false_eq_true,true_and]
      have eg : (𝔼 v, bit (gate (layer i) t s) v) = (hit i : ℝ) := by
        unfold hit;rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast];exact h
      have w := failT_le _ _ (offer_sub i t s) eg (offer_mean hi ht)
        (by exact_mod_cast hy) (by exact_mod_cast hxy)
        (u:=(skip i:ℝ)) (by exact_mod_cast hu)
        (by have w := (Rat.cast_le (K:=ℝ)).mpr hb;push_cast at w;exact w) _
        (Goodn.nodup merkleNodeOf rsd g) 14
      rw [Goodn.len merkleNodeOf rsd g] at w
      refine le_trans ?_ (w.trans (add_le_add_left (miss_le i hi nt) _))
      unfold pr
      refine ex_le_ex fun f => ?_
      by_cases z : rejected i t s (o,f) <;> unfold rejected at * <;> simp [failT,z]
    · simp only [E,g,not_false_eq_true,not_true,false_and]
      simp [pr,miss];positivity
  have r : pr (rootFail i t s) ≤ pr (fun p => E p ∨ (¬ E p ∧ rejected i t s p)) :=
    pr_mono (by unfold rootFail E;intro p;tauto)
  refine (r.trans ((pr_or _ _).trans (add_le_add hE hR))).trans ?_
  rw [←add_assoc,pe]
  conv_rhs => rw [Rat.cast_add,Rat.cast_pow]
  rw [←Rat.cast_add]
  exact add_le_add_left ((Rat.cast_le (K:=ℝ)).mpr bound) _

#print axioms root_fail
end
end Alias29.SearchCost
