import Uniform2754CarrierPathLane
import Uniform2754CarrierRankBills

/-! Sum all displacements to obtain an ordinary lane charge at one
fixed output census. Paths whose early count differs contribute zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section

def fixedLane (r : Ranked) (H k K j : ℕ) (ws : List ℕ) :=
  ∑ i ∈ range (r.a+1), ∑ b ∈ range (H+1),
    unscale H (r.seeds i) b * lane true (rawBlock r k i ws)
      ⟨i,0,b,0,0⟩ ⟨k,K-k,j,0,0⟩

theorem sum_displacements (r : Ranked) (H k K j : ℕ) (ws : List ℕ)
    (hk : k ≤ r.a) (hK : K = r.a+r.menu.input.e)
    (valid : (indices ws).2.1 ≤ (indices ws).1) :
    (∑ v ∈ range (j+1), rawLane r H k v (j-v) ws) = fixedLane r H k K j ws := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e ∧
      (indices ws).1 - (indices ws).2.1 ≤ j
  · let d := (indices ws).1 - (indices ws).2.1
    have hd : d ≤ j := hit.2
    rw [sum_eq_single_of_mem d (mem_range.mpr (by omega))]
    · rw [rawLane,if_pos ⟨by unfold d; omega,hit.1⟩,Nat.add_sub_of_le hd,
        show r.a-k+r.menu.input.e = K-k by omega,fixedLane]
    · intro v _ ne
      rw [rawLane,if_neg (by unfold d at ne; omega)]
  · rw [sum_eq_zero,fixedLane]
    · symm
      refine sum_eq_zero fun i _ => sum_eq_zero fun b _ => ?_
      rw [off,mul_zero]
      simp only [target,rawBlock,if_true,Census.mk.injEq]
      omega
    · intro v hv
      have := mem_range.mp hv
      rw [rawLane,if_neg (by omega)]

def fixedMenu (H k K j : ℕ) (r : Ranked) :=
  ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (fixedLane r H k K j)).sum

def matchesTarget (k K : ℕ) (r : Ranked) :=
  k ≤ r.a ∧ K = r.a+r.menu.input.e ∧ r.menu.input.fs.length ≤ 4 ∧
    ∀ ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a, (indices ws).2.1 ≤ (indices ws).1

theorem fee_target (r : Ranked) (H k K j : ℕ) (ok : matchesTarget k K r) :
    (∑ v ∈ range (j+1), r.fee H v (j-v)) = fixedMenu H k K j r := by
  obtain ⟨hk,hK,len,valid⟩ := ok
  simp only [fee_lane r H k _ _ hk len,fixedMenu]
  generalize _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a = ps at valid ⊢
  induction ps with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [sum_displacements r H k K j w hk hK (valid w (by simp)),
      ih (fun p hp => valid p (by simp [hp]))]

theorem amount_target (rs : List Ranked) (H k K j : ℕ)
    (ok : ∀ r ∈ rs, matchesTarget k K r) :
    Ranked.amount H j rs =
      (H.factorial : ℚ) * 256^H * (rs.map (fixedMenu H k K j)).sum := by
  unfold Ranked.amount
  congr 1
  induction rs with
  | nil => simp [Ranked.cost]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,Ranked.cost,sum_add_distrib]
    rw [fee_target r H k K j (ok r (by simp)),ih (fun s hs => ok s (by simp [hs]))]

#print axioms amount_target
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
