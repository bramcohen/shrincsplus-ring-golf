import Uniform2754SmallDueTotal
import Uniform2754SmallDueMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}
namespace Early
variable {g : H → Status} {r : H → Run}

/-- Only the gate uses the adjusted release date. Fees still use the original status. -/
def gateAt : Status → Status
  | .released a t x m => .released (if a=6 ∧ premium x m=4 then 5 else a) t x m
  | s => s

def shape (g : H → Status) := gateAt ∘ g
@[simp] theorem liveAt (s : Status) : (gateAt s).live = s.live := by cases s <;> rfl

theorem same (g : H → Status) (r : H → Run) (u : ℕ) :
    entered (shape g) r = entered g r ∧ live (shape g) = live g ∧
    Wide.available u 8 (shape g) = Wide.available u 8 g ∧
    live (moved 8 (shape g) r) = live (moved 8 g r) ∧
    tariff (shape g) r 1 = tariff g r 1 := by
  refine ⟨by simp [entered,shape],by simp [live,shape],by simp [Wide.available,Paired.menu,shape],?_,
    by simp [tariff,unitFee,shape]⟩
  ext j
  simp only [live,mem_filter,moved,afterwards,Status.after,shape,Function.comp_apply]
  split_ifs <;> simp

theorem openAt {s : Status} {i : ℕ} (h : s.rate u 8 i ≠ 0)
    {a t x : ℕ} {m : Bool} (e : gateAt s = .released a t x m) :
    a ≠ 7 ∧ (a=6 → 2 ≤ i) := by
  cases s with
  | released w z v p =>
    simp only [gateAt,Status.released.injEq] at e
    have : w ≠ 7 := by intro hw;subst w; simp [Status.rate,enter] at h
    split at e
    · omega
    rename_i off
    refine ⟨by omega,fun ha => ?_⟩
    have eq : w=6 := by omega
    have diff : premium v p ≠ 4 := fun he => off ⟨eq,he⟩
    by_contra! small
    simp [Status.rate,eq,enter,small,diff] at h
  | _ => cases e

theorem permits {m : Mask} (ok : finalMass g u 8 m r ≠ 0) : allowed (shape g) 8 r := by
  rw [allowed,(same g r u).1]
  intro j hj
  have pay : (g j).rate u 8 (r j).first ≠ 0 := by
    intro z
    apply ok
    unfold finalMass
    rw [prod_eq_zero (mem_univ j) (by simp [Wide.fee,Paired.cost,Choice.shape,(mem_filter.mp hj).2.2,z]),zero_mul]
  simp only [layer,show 1 ≤ (8:ℕ) by decide,show 2 ≤ (8:ℕ) by decide,if_true,released,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,x,t,e⟩
    exact (openAt pay e).1 rfl
  rintro ⟨a,x,t,e⟩
  exact (openAt pay e).2 rfl
#print axioms permits
end Early
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
