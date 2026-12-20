import Uniform2754CarrierSlotStamps
import Uniform2754ChainRepairPhysicalLate

/-! The stamp counts agree with the block fields. Single-use of every
label fixes the total, and every returning label occurs in a stamp. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid PhysicalRanks
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {b : Bin n}
set_option maxHeartbeats 1800000

theorem tagged_length (y : Run) (xs : List Visit)
    (one : (if y≠.dark then 1 else 0) + xs.length ≤ 1) :
    xs.length = takeBit ((view y xs).tags=true) := by
  cases xs with
  | nil => unfold view; split_ifs <;> rfl
  | cons v xs =>
    have dark : y=.dark := by by_contra h; simp [h] at one
    simp only [List.length_cons] at one
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    by_cases h : v.now <;> simp [view,dark,e,h,Operation.tags,takeBit]

theorem count_returns (R : Finset (Fin n)) (X : Stamps (Fin n))
    (bound : ∀ i, (Hybrid.stamped i X).length ≤ 1)
    (live : ∀ i ∈ R, Hybrid.stamped i X ≠ []) :
    returns (partsOf R X) = R.card := by
  rw [(part_totals R X).2]
  have one (i) (hi : i ∈ R) : (Hybrid.stamped i X).length = 1 := by
    have pos := List.length_pos_iff.mpr (live i hi)
    have := bound i
    omega
  rw [sum_congr rfl one]
  simp

theorem slot_counts (ok : b.available g q f d M z) :
    let ps := partsOf b.M (b.Y.sheet g d)
    let w := b.Y.stat g d b.M
    marks ps = w.marks ∧ early ps = w.early ∧ returns ps = w.returns := by
  intro ps w
  have hm : marks ps = w.marks := by
    rw [(part_totals _ _).1]
    change _ = ∑ i, takeBit (((b.Y.ops g d) i).tags=true)
    refine sum_congr rfl fun i _ => ?_
    have h := oneVisit ok i
    simp only [Bin.sheet,splitRead,Body.sheet,stamped_eq,Hybrid.cell,participants,mem_filter,
      mem_univ,true_and] at h ⊢
    exact tagged_length (b.Y.run i) _ h
  refine ⟨hm,?_,?_⟩
  · have e := part_early b.M (b.Y.sheet g d)
    rw [hm] at e
    exact Nat.add_left_cancel (e.trans (lateCount ok).symm)
  · refine count_returns b.M (b.Y.sheet g d) ?_ (touched ok)
    intro i
    have h := oneVisit ok i
    rw [Bin.sheet,splitRead] at h
    exact le_trans (Nat.le_add_left _ _) h

#print axioms slot_counts
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
