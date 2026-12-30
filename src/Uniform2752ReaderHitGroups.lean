import Uniform2752ReaderInputLaw
import Uniform2752ReaderMiddleLaw

/-! Partition a usable population by the frozen data, row and active bit.
Only groups reached by an actual hit need a conditional law. The physical
output target is deliberately absent from the group key. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Uniform2754.Menu.Transport InputBill
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 10000

variable {W : Type} [Fintype W] {n : ℕ} (b : W → Fin n → Bid) (hit : W → ℕ → Prop)
    {T : Fin n → Type} [∀ i, Fintype (T i)] (tag : ∀ i, W → T i)

def rowKey (i : Fin n) (w : W) := (tag i w, (b w i).row, (b w i).active)

def bucket {Y : Type} (f : W → Y) (y : Y) :=
  @Finset.filter W (fun w => f w = y) (Classical.decPred _) univ

theorem mem_bucket {Y : Type} (f : W → Y) (y : Y) (w : W) :
    w ∈ bucket f y ↔ f w = y := by
  simp only [bucket, mem_filter, mem_univ, true_and]

def peers (i : Fin n) (w : W) := bucket (rowKey b tag i) (rowKey b tag i w)

def chargedAt (part : Bid → Prop) (i : Fin n) (w : W) := hit w i.val ∧ part (b w i)

theorem hit_groups (part : Bid → Prop) (rate : Bid → ℚ)
    (nn : ∀ z, 0 ≤ rate z)
    (row : ∀ z : Bid, rate ⟨z.row,z.active,fun _ => False⟩ = rate z)
    (law : ∀ i w, chargedAt b hit part i w →
      (((peers b tag i w).filter (chargedAt b hit part i)).card : ℚ) ≤
        (peers b tag i w).card * rate (b w i)) :
    StepBound (fun _ => True) b hit part rate := by
  let price := fun (i : Fin n) (t : T i × Fin 14 × Bool) =>
    rate ⟨t.2.1,t.2.2,fun _ => False⟩
  refine grouped_steps (fun _ => True) b hit part rate (rowKey b tag) price ?_ ?_
  · intro i w
    rw [if_pos trivial]
    exact (row (b w i)).le
  · intro i t
    dsimp only
    have fe (s : Finset W) : s.filter (occurs (fun _ => True) b hit part i) =
        s.filter (chargedAt b hit part i) := by
      ext w
      simp only [mem_filter, occurs, chargedAt, true_and]
    rw [fe]
    have align (d : DecidablePred (fun w => rowKey b tag i w = t)) :
        @Finset.filter W (fun w => rowKey b tag i w = t) d univ =
        bucket (rowKey b tag i) t := by
      unfold bucket
      rw [Subsingleton.elim d (Classical.decPred _)]
    rw [align]
    by_cases h : ∃ w, rowKey b tag i w = t ∧ chargedAt b hit part i w
    · obtain ⟨w,rfl,e⟩ := h
      have eq : price i (rowKey b tag i w) = rate (b w i) := row _
      rw [eq]
      exact law i w e
    · have empty : ((bucket (rowKey b tag i) t).filter
          (chargedAt b hit part i)) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun w hw => h ?_
        obtain ⟨hw,e⟩ := mem_filter.mp hw
        exact ⟨w,(mem_bucket _ _ _).mp hw,e⟩
      rw [empty, card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (nn _)

theorem low_groups
    (law : ∀ i w, chargedAt b hit low i w →
      InputLaw (peers b tag i w) (chargedAt b hit low i) (b w i).lowFee) :
    StepBound (fun _ => True) b hit low Bid.lowFee := by
  refine hit_groups b hit tag low Bid.lowFee ?_ (fun _ => rfl)
    (fun i w e => input_count _ _ _ (law i w e))
  intro z
  unfold Bid.lowFee
  split
  · exact z.valid.1
  · exact le_rfl

theorem high_groups
    (law : ∀ i w, chargedAt b hit high i w →
      InputLaw (peers b tag i w) (chargedAt b hit high i) (b w i).highFee) :
    StepBound (fun _ => True) b hit high Bid.highFee := by
  refine hit_groups b hit tag high Bid.highFee ?_ (fun _ => rfl)
    (fun i w e => input_count _ _ _ (law i w e))
  intro z
  unfold Bid.highFee
  split
  · exact z.valid.1
  · exact le_rfl

theorem mid_groups
    (law : ∀ i w, chargedAt b hit mid i w →
      MiddleLaw (peers b tag i w) (chargedAt b hit mid i)) :
    StepBound (fun _ => True) b hit mid (fun z => if mid z then Probe.ceiling else 0) := by
  refine hit_groups b hit tag mid _ ?_ ?_ ?_
  · intro z
    split <;> decide +kernel
  · intro z
    cases z
    rfl
  · intro i w e
    rw [if_pos e.2]
    exact middle_count _ _ (law i w e)

end
end Uniform2754.Compiler.Tape.ReaderService.Account
