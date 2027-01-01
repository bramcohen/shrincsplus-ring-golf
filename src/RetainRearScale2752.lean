import RetainRearOrder2752
import RetainRearUnit2752
import RetainCookTransfer2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Finset Reentry.Partial.Flex
open Reentry.Partial.Flex.RearGeometry2752
open Reentry.Partial.Flex.Wide.History2754 (catalogue)
open Reentry.Partial.Flex.Wide.History2754.Draws (supportedAt)
open PhysicalSum.ChainRim.RearUnits2752
open RetainRearFields2752 (entry basic weighted)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def atBand (d : Fin 4) (J j : ℕ) :=
  supportedAt J (catalogue d J) (RetainRearFields2752.credit J j)

theorem occupied (d : Fin 4) (J j : ℕ) (hu : J ≤ 8) (hj : j < J) :
    (atBand d J j).Nonempty := by
  rw [atBand, credit_band J j hu hj]
  exact ⟨_,(support_iff d J j hu hj _).mpr (Or.inl rfl)⟩

theorem sumAt (d : Fin 4) (J j : ℕ) (hu : J ≤ 8) (hj : j < J)
    (g : Wide.Ticket → ℚ) :
    ∑ t ∈ atBand d J j, g t =
      g (RearGeometry2752.edge d j (hj.trans_le hu)) +
        if j = 0 then 0 else g (inside d j (hj.trans_le hu)) := by
  let a := RearGeometry2752.edge d j (hj.trans_le hu)
  let b := inside d j (hj.trans_le hu)
  have ne : a ≠ b := by
    intro e
    have h := congrArg Wide.Ticket.j e
    change j = j+1 at h
    omega
  rw [atBand, credit_band J j hu hj]
  by_cases z : j = 0
  · have he : supportedAt J (catalogue d J) (RearGeometry2752.band J j) = {a} := by
      ext t
      rw [support_iff d J j hu hj, mem_singleton]
      simp only [Nat.not_lt.mpr z.le, false_and, or_false, a]
    rw [he, sum_singleton, if_pos z, add_zero]
  · have he : supportedAt J (catalogue d J) (RearGeometry2752.band J j) = {a,b} := by
      ext t
      rw [support_iff d J j hu hj, mem_insert, mem_singleton]
      simp only [Nat.pos_of_ne_zero z, true_and, a, b]
    rw [he, sum_pair ne, if_neg z]

theorem ordinary (d : Fin 4) (J j : ℕ) (hu : J ≤ 8) (hj : j < J) (b : Bool) :
    PhysicalSum.ChainRim.menu (atBand d J j) lateUnit b * 1024 = RetainRearFields2752.basic d.val j b := by
  unfold PhysicalSum.ChainRim.menu
  rw [sumAt d J j hu hj, add_mul, edge_eq, RetainRearFields2752.basic]
  by_cases z : j = 0
  · rw [if_pos z, if_pos z, zero_mul, add_zero, add_zero]
  · rw [if_neg z, if_neg z, inside_eq, Nat.cast_add]

theorem fresh_eq (d : Fin 4) (J j : ℕ) (hu : J ≤ 8) (hj : j < J) (w : ℕ) (b : Bool) :
    PhysicalSum.ChainRim.fresh (atBand d J j) w b * 1024 = weighted w d.val j b := by
  unfold PhysicalSum.ChainRim.fresh
  rw [sumAt d J j hu hj, add_mul, mul_assoc, edge_eq, weighted]
  by_cases z : j = 0
  · rw [if_pos z, if_pos z, zero_mul, add_zero, add_zero, slot_eq, Nat.cast_mul]
    rfl
  · rw [if_neg z, if_neg z, mul_assoc _ (lateUnit _ _), inside_eq,
      slot_eq, slot_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    rfl

theorem scaled (d : Fin 4) (J j : ℕ) (hu : J ≤ 8) (hj : j < J) (q w : ℕ) :
    Scaled (atBand d J j) w (entry q w d.val J j) :=
  ⟨ordinary d J j hu hj false,ordinary d J j hu hj true,
    fresh_eq d J j hu hj w false,fresh_eq d J j hu hj w true⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
