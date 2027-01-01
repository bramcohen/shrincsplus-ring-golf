import HeavyCenterSubset2752
import HeavyFinalProfiles2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def jointKey (z : Cell n) : _root_.Uniform2752.Heavy.Final.Profile :=
  ⟨z.val.1,z.val.2.recent,z.val.2.high,z.val.2.mid⟩

theorem jointKey_inj : Function.Injective (jointKey (n:=n)) := by
  rintro ⟨⟨c,⟨a,h,m⟩⟩,hc⟩ ⟨⟨d,⟨b,l,r⟩⟩,hd⟩ eq
  simp only [jointKey,_root_.Uniform2752.Heavy.Final.Profile.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

theorem end_two (r : Row) (A : Finset (Cell n)) (s : State) :
    onSet r A (r.last+1) s ≤ 2 := by
  have h := _root_.Uniform2752.Heavy.Final.width r s (A.image jointKey)
  rw [sum_image jointKey_inj.injOn] at h
  unfold onSet
  refine le_trans (sum_le_sum fun z _ => ?_) h
  simp only [centerFuture,Nat.sub_self,centerBack,centerEnd,terminal,
    _root_.Uniform2752.Heavy.Final.fits,jointKey]
  split_ifs <;> norm_num <;> grind

def pendingWeight (s : State) : ℚ := if s.pending then 5 else 1

theorem weight_one (s : State) : 1 ≤ pendingWeight s := by
  unfold pendingWeight
  split <;> norm_num

def retainedCell (r : Row) (l : Layer) (z : Cell n) := value (centerEnd r z.val) l

theorem set_end (r : Row) (A : Finset (Cell n)) (l : Layer) :
    value (onSet r A (r.last+1)) l = ∑ z ∈ A, retainedCell r l z := by
  simp only [onSet,centerFuture,Nat.sub_self,centerBack,retainedCell]
  exact value_sum A (fun z => centerEnd r z.val) l

theorem envelope_loss {I : Type} [Fintype I] (M Y : I → ℚ) (E : ℚ)
    (budget : ∀ A : Finset I, (∑ z ∈ A, 2^256 * M z) ≤ (∑ z ∈ A, Y z) + 2*E) :
    (∑ z, (max (Y z) (2^256 * M z) - Y z)) ≤ 2*E := by
  let A := univ.filter (fun z => Y z < 2^256 * M z)
  refine le_trans ?_ (sub_le_iff_le_add'.mpr (budget A))
  rw [← sum_sub_distrib]
  unfold A
  rw [sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · next h => rw [max_eq_right h.le]
  · next h => rw [max_eq_left (le_of_not_gt h),sub_self]

#print axioms jointKey_inj
#print axioms end_two
#print axioms weight_one
#print axioms set_end
#print axioms envelope_loss
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
