import Uniform2754ChainLateProofProfileRank
import Uniform2754ChainLateProofDatedLimits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def packed (n recent high mid : ℕ) : Profile :=
  let r := min n recent
  let h := min r high
  ⟨r,h,min (r-h) mid⟩

theorem packedCovers {v : Population k n j x} {a b c : ℕ}
    (r : (univ.filter (fun i => 1 < v.base i)).card ≤ a)
    (h : (univ.filter (fun i => 4 < v.base i)).card ≤ b)
    (m : (univ.filter (fun i => 2 < v.base i)).card ≤ b+c) :
    (packed n a b c).covers v := by
  let S := fun t : ℚ => univ.filter (fun i => t < v.base i)
  have mono (s t : ℚ) (e : s ≤ t) : (S t).card ≤ (S s).card := by
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,e.trans_lt (mem_filter.mp hi).2⟩
  have u : (S 1).card ≤ n := by simpa using card_le_univ (S 1)
  have v₂ := mono 1 2 (by norm_num)
  have v₄ := mono 2 4 (by norm_num)
  change (S 1).card ≤ a at r
  change (S 4).card ≤ b at h
  change (S 2).card ≤ b+c at m
  apply Profile.ofCounts
  · change (S 4).card ≤ min (min n a) b
    omega
  · change (S 2).card ≤ min (min n a) b + min (min n a - min (min n a) b) c
    omega
  · exact le_min u r

def flagged (v : Population k n j x) (age : ℕ) :=
  v.R.filter fun i => (v.d i).natAbs ≠ 1 ∧ j+1 - v.r i < age

def active (v : Population k n j x) :=
  v.C ∪ v.R.filter (fun i => j+1 - v.r i < 11)

theorem packedFromDates {v : Population k n j x} {a b c : ℕ}
    (r : (active v).card ≤ a) (h : (flagged v 9).card ≤ b)
    (m : (flagged v 10).card ≤ b+c) :
    (packed n a b c).covers v := by
  apply packedCovers
  · refine le_trans (card_le_card ?_) r
    intro i hi
    simpa only [active,mem_union,mem_filter] using v.recent i (mem_filter.mp hi).2
  · refine le_trans (card_le_card ?_) h
    intro i hi
    obtain ⟨a₁,a₂,_,a₄⟩ := v.expensive i 4 (by norm_num) (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨a₁,a₂,a₄ le_rfl⟩
  · refine le_trans (card_le_card ?_) m
    intro i hi
    obtain ⟨a₁,a₂,a₃,_⟩ := v.expensive i 2 le_rfl (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨a₁,a₂,a₃⟩
#print axioms packedFromDates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
