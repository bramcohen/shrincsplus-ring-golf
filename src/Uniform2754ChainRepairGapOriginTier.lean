import Uniform2754ChainRepairGapOriginCell
import Uniform2754ChainRepairGapOriginEstimate
import Uniform2754ChainRepairGapLoadBand

/-! The only tier reached by a zero-load origin cell depends on the
initial count alone. The outside bound can be chosen independently of
the prices used in the binomial average. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest

def initialTier (k : ℕ) : Tier := ⟨k, min 1 k, 0⟩

theorem origin_grouping (fit : FitsSummary n (origin k) s) (c : ℕ) :
    grouping n c s k = initialTier k := by
  have hx : s.pop 1 = 0 := fit.x
  have hy : s.pop 2 = 0 := fit.y
  have hz : s.pop 3 = 0 := Nat.eq_zero_of_le_zero fit.z
  have hk : k ≤ n := by simpa [origin] using fit.size
  simp [grouping,initialTier,hx,hy,hz,fit.tx rfl,fit.ty rfl,fit.tz rfl,
    min_eq_right hk]

def tierCap (n : ℕ) (V : Tier → ℚ) :=
  ∑ i ∈ range (n+1), ∑ h ∈ range 4, ∑ m ∈ range 2, |V ⟨i,h,m⟩|

theorem tierCap_nonneg (n : ℕ) (V : Tier → ℚ) : 0 ≤ tierCap n V := by
  unfold tierCap
  positivity

theorem tierCap_bound (V : Tier → ℚ) (t : Tier) (ht : Tier.ok n t) : V t ≤ tierCap n V := by
  obtain ⟨i,h,m⟩ := t
  obtain ⟨hi,hh,hm,_⟩ := ht
  refine (le_abs_self _).trans ?_
  unfold tierCap
  apply le_trans _ (single_le_sum (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hi)))
  apply le_trans _ (single_le_sum (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hh)))
  exact single_le_sum (f := fun r => |V ⟨i,h,r⟩|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hm))

theorem tier_estimate {c : ℕ} (hc : c < 4) (V : Tier → ℚ) (q : ℕ → ℚ)
    (pos : ∀ t, Tier.ok n t → 0 ≤ V t)
    (nn : ∀ k, k ≤ n → 0 ≤ q k)
    (cost : ∀ k, k ≤ n → V (initialTier k) * prefixPower u n 0 c k ≤ q k) :
    Estimate n u n 0 c
      (fun s r => if Tier.ok n (grouping n c s r) then V (grouping n c s r) else 0)
      (fun _ => originQ n (tierCap n V) q) (fun _ => tierCap n V) := by
  apply origin_estimate (tierCap_nonneg n V) _ nn
  · intro k hk s fit
    have ht : Tier.ok n (initialTier k) := by unfold Tier.ok initialTier; dsimp; omega
    rw [shortCell_free _ _ _ hc]
    simp only [origin_grouping fit, if_pos ht]
    exact cost k hk
  · intro s r
    split
    · rename_i ok
      exact ⟨pos _ ok,tierCap_bound V _ ok⟩
    · exact ⟨le_rfl,tierCap_nonneg n V⟩

#print axioms tier_estimate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
