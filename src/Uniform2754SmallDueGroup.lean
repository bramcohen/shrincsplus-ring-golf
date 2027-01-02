import Uniform2754SmallDueTotal
import Uniform2754SmallDueMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
section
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
end

variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}
namespace Early
theorem highest (h : Paired.History2754Arrival.domain b g) (j : H) (i u : ℕ) :
    (g j).rate u b i ≤ (g j).rate u b (high b (g j)) := by
  have valid := h j
  cases e : g j with
  | centered | pending => exact le_rfl
  | released a t r m =>
    rw [e] at valid
    have rad : 0 < r := by rcases valid.2.2.1 with p|p|p <;> omega
    have hi : 1 ≤ premium r m := by unfold premium;split <;> omega
    simp only [Status.rate,high]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Nat.cast_le.mpr
    unfold enter
    split_ifs <;> omega

theorem upper (h : Paired.History2754Arrival.domain 8 g) (m : Mask) (u : ℕ) (r : H → Run) :
    finalMass g u 8 m r ≤ charge g u 8 (entered g r) *
      (if allowed (shape g) 8 r then tariff g r 1 * History2754.coeff 8 (Choice.plain ∘ r) m else 0) := by
  split
  · have eq : (∏ j,Wide.fee u 8 (g j) (r j)) = paidSend g u 8 r 1 := by simp [paidSend]
    have top : ticket u 8 g r ≤ charge g u 8 (entered g r) :=
      prod_le_prod (fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..))
        (fun j _ => mul_le_mul_of_nonneg_left (highest h j _ _) (by norm_num))
    unfold finalMass
    change (∏ j,Wide.fee u 8 (g j) (r j)) * _ ≤ _
    rw [eq,splitPayment,mul_assoc]
    refine mul_le_mul_of_nonneg_right top (mul_nonneg ?_ (coeffNN ..))
    simp only [tariff,ite_self,mul_one]
    exact prod_nonneg fun _ _ => by unfold unitFee;split_ifs <;> positivity
  rename_i no
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun z => no (permits z))
#print axioms upper
end Early
end Cohorts
end

variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}
namespace Early

abbrev Trace8 (H : Type) := Finset H → ℕ → ℚ

def groupMass (g : H → Status) (u k : ℕ) (m : Mask) (V : Trace8 H) :=
  ∑ r ∈ Wide.available u 8 g, finalMass g u 8 m r *
    (if activations g r < k then V (entered g r) (live (moved 8 g r)).card else 0)

def groupPrice (g : H → Status) (u k : ℕ) (m : Mask) (V : Trace8 H) :=
  ∑ S ∈ (eligible 8 (shape g)).powerset, charge g u 8 S *
    (if S.card < k then max 0 (evalPowers u 8 m 1 (live g).card S.card
      (S ∩ layer 8 2 (shape g)).card (V S)) else 0)

theorem groupBound (h : Paired.History2754Arrival.domain 8 g) (m : Mask) (u k : ℕ)
    (V : Trace8 H) (pos : ∀ S j,0 ≤ V S j) :
    groupMass g u k m V ≤ groupPrice g u k m V := by
  have mem : ∀ r ∈ Wide.available u 8 g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold groupMass groupPrice
  rw [←sum_fiberwise_of_maps_to mem]
  conv_rhs => rw [show (eligible 8 (shape g)).powerset =
    univ.filter (fun S => S ⊆ eligible 8 (shape g)) by ext; simp,sum_filter]
  refine sum_le_sum fun S _ => ?_
  by_cases sub : S ⊆ eligible 8 (shape g)
  · rw [if_pos sub]
    by_cases small : S.card < k
    · rw [if_pos small]
      have nn : 0 ≤ charge g u 8 S :=
        prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) nn)
      have eq := powersEval u 8 m S sub 1 (V S)
      rw [(same g (fun _ => .dark) u).2.1] at eq
      simp only [show (8:Fin 11).val=8 by rfl] at eq
      rw [←eq,lineSum,mul_sum,sum_filter]
      simp only [show (8:Fin 11).val=8 by rfl,(same g (fun _ => .dark) u).2.2.1]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨entry,_,_,after,fee⟩ := same g z u
      rw [cut]
      simp only [show (8:Fin 11).val=8 by rfl]
      rw [gateEq sub,entry,after,fee]
      by_cases e : entered g z=S
      case neg => simp [Masks.ind,e]
      rw [if_pos e]
      have transfer :
          Masks.ind (entered g z = S ∧ allowed (shape g) 8 z) * tariff g z 1 *
            History2754.coeff 8 (Choice.plain ∘ z) m =
            (if allowed (shape g) 8 z then tariff g z 1 * History2754.coeff 8 (Choice.plain ∘ z) m else 0) := by
        by_cases h1 : allowed (shape g) 8 z <;> simp [Masks.ind,e,h1]
      rw [transfer]
      have a : activations g z=S.card := congrArg Finset.card e
      rw [a,if_pos small,e,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper h m u z) (pos ..)
    rw [if_neg small,mul_zero]
    refine le_of_eq (sum_eq_zero fun z hz => ?_)
    have a : activations g z=S.card := congrArg Finset.card (show entered g z=S from (mem_filter.mp hz).2)
    rw [a,if_neg small,mul_zero]
  rw [if_neg sub]
  refine le_of_eq (sum_eq_zero fun z hz => ?_)
  have off : finalMass g u 8 m z=0 := by
    by_contra ok
    exact sub (by rw [←(mem_filter.mp hz).2,←(same g z u).1];exact member (permits ok))
  rw [off,zero_mul]
#print axioms groupBound
end Early
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
