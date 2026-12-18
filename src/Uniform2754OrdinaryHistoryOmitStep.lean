import Uniform2754OrdinaryHistoryOmitJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
    {F G : Paired.Local H} {B E z : ℚ}

theorem omitStep (hu : Width u) (h : domain b g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (f : Bits 4) (i s : Bool) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (cap : ∀ l o v,domain (b+1) v → F l o v ≤ B)
    (le : ∀ l o v,domain (b+1) v → unique v → F l o v ≤ G l o v + E) :
    linear u b f defer F i s g ≤
      keepFee u b k (stencil b f) defer (fun _ => G) i s g + (9*E + 4*B*err k z) := by
  let W := fun (d : Mask) => quoteWord b d (G (pending d) (paid s d)) g defer
  let V := fun (d : Mask) => quoteWord b d (F (pending d) (paid s d)) g defer
  have t (d : Mask) (a : Labeling (needMask i d) H)
      (e : Choices g u b (stencil b f) (role a)) (r : H → Fin (radix b)) :
      V d (picked e) r ≤ B ∧ V d (picked e) r ≤ W d (picked e) r + E := by
    let A := fun y => matchesMask b d (picked e) r y
    have q : avg (fun j => Masks.ind (A j)) ≤ 1 := avgOne fun _ => by unfold Masks.ind;split <;> norm_num
    constructor
    · exact (mul_le_mul_of_nonneg_left (cap _ _ _ (next h e)) (nonnegAvg A)).trans
        (mul_le_of_le_one_left hB q)
    apply (mul_le_mul_of_nonneg_left (le _ _ _ (next h e) (retainUnique h un e)) (nonnegAvg A)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left hE q)
  unfold linear advanceFee keepFee
  apply le_trans (sum_le_sum (s:=univ) fun d _ => omitJoint (k:=k)
    (V:=V d) (W:=W d) (m:=needMask i d) (f:=stencil b f) hu h un hq hz hB hE
    (fun a e r => (t d a e r).1) (fun a e r => (t d a e r).2))
  rw [sum_add_distrib,←mul_sum,needPower]
  apply add_le_add le_rfl
  have pp := mul_nonneg hB (errPos (k:=k) hz)
  cases i <;> norm_num <;> linarith

#print axioms omitStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
