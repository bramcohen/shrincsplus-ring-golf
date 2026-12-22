import Uniform2754OrderedGapEnvelopePoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000


theorem manual_le (u b k : ℕ) (p : Bool → ℕ) (s : Quad)
    (h : ∀ i, s i ≤ cap b+1) (m : Masks.Mask) :
    16^4 * manualTerm u b k p false s 1 m ≤ envelope b k (p false) (p true) m := by
  have d (i : Fin 4) : slotRate u b false s 1 i ≤ 64*radix b := by
    unfold slotRate
    split
    · exact Nat.zero_le _
    exact slot_le b s h i
  have e (a : Bool) : bandRateAt u b false s 1 a ≤ 128*radix b := by
    have d0 := d 0
    have d1 := d 1
    have d2 := d 2
    have d3 := d 3
    cases a <;> simp only [bandRateAt,if_true,Bool.false_eq_true,if_false] <;> omega
  exact point_le b k (p false) (p true) m _ _ _ _ (center_le b s h) (e true) (e false)
    (ask_le b s h u m)

theorem compact_le (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (s : Quad)
    (hc : c < 4) (h : ∀ i, Prefix.Mixed.Ending.clipped b c s i ≤ cap b.val+1) (m : Masks.Mask) :
    16^4 * compact b c u k p (Prefix.Mixed.Ending.clipped b c s) 1 m ≤ envelope b.val k (p false) (p true) m := by
  let t := Prefix.Mixed.Ending.clipped b c s
  have w (i : Fin 4) : shortOff b c t 1 i ≤ offAmount b.val false t 1 i := by
    rw [clipped_slot b c s hc]
    split
    · exact le_rfl
    exact Nat.zero_le _
  have d (i : Fin 4) : fromSlot b c u t 1 i ≤ 64*radix b.val := by
    unfold fromSlot
    split
    · exact Nat.zero_le _
    exact (w i).trans (slot_le b.val t h i)
  have e (a : Bool) : available b c u t 1 a ≤ 128*radix b.val := by
    have d0 := d 0
    have d1 := d 1
    have d2 := d 2
    have d3 := d 3
    cases a <;> simp only [available,if_true,Bool.false_eq_true,if_false] <;> omega
  have r (i : Fin 4) : required b c u t 1 m i ≤ Paired.ask u b.val false t 1 m i := by
    unfold required Paired.ask
    split_ifs <;> first | exact le_rfl | exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (w i) _)
  have a (i : Fin 4) := (Nat.mul_le_mul_left 16 (r i)).trans (ask_le b.val t h u m i)
  exact point_le b.val k (p false) (p true) m _ _ _ _
    ((clipped_center b c s hc).le.trans (center_le b.val t h)) (e true) (e false) a

#print axioms manual_le
#print axioms compact_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
