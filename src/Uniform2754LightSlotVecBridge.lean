import Uniform2754LightSlotVec
import Uniform2754LightArrivalExpansion

/-! UNTESTED. Identify the computable table directly at every digit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Contacts Paths Paired.Duty.RefinedGate
open Paired (Window blockProduct)
open Uniform2754.LightSlot
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

private theorem slotMass_eq (u b q : ℕ) (w : Window) (E L : ℕ) :
    slotMass (q-w.k-w.x-w.y-w.z) w.y w.z w.ty w.tz (num u b) (den u b / 4096) E L =
      Paired.Duty.RefinedGate.integerBlock w u b q E L := by
  simp only [Paired.Duty.RefinedGate.integerBlock, blockProduct, Paired.Duty.erased, one_pow, one_mul] <;> rfl

private theorem unpack_digit (R z i : ℕ) :
    _root_.Alias29.Radix.unpack R z i = z / R^i % R := by
  induction i generalizing z with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ i ih =>
    rw [_root_.Alias29.Radix.unpack, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem slotVec_incomingWord (u b q : ℕ) (w : Window) (n e : ℕ) :
    slotVec q (q-w.k-w.x-w.y-w.z) w.y w.z w.ty w.tz (num u b) (den u b / 4096) n e =
      incomingWord u b q w (e+(q+1)*(n-e)) := by
  rw [incomingWord, unpack_digit]
  simp only [slotVec, slotMass_eq, capCode, capBase]

#print axioms slotVec_incomingWord

open Paired.Duty.RefinedGate.ArrivalExpansion

private theorem slot_total (w : Window) (u b age tag count : ℕ)
    (h : count = 0 → tag = 0) :
    slotCount (ArrivalExpansion.slots w u b age tag count) = count := by
  simp only [ArrivalExpansion.slots, slotCount]
  by_cases zero : count = 0
  · simp [zero, h zero]
  · split <;> omega

private theorem slot_append (xs ys : List SlotGroup) :
    slotCount (xs ++ ys) = slotCount xs + slotCount ys := by
  induction xs with
  | nil => simp [slotCount]
  | cons g xs ih => simp only [List.cons_append, slotCount, ih, Nat.add_assoc]

private theorem last_to_first (q : ℕ) (g : SlotGroup) (gs : List SlotGroup) :
    ArrivalExpansion.expansion q (gs ++ [g]) = ArrivalExpansion.expansion q (g :: gs) := by
  rw [← series_coeff, ← series_coeff]
  have aux : ArrivalExpansion.series q (gs ++ [g]) = ArrivalExpansion.factor q g * ArrivalExpansion.series q gs := by
    induction gs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.cons_append, ArrivalExpansion.series, ih, ArrivalExpansion.series, mul_left_comm]
  rw [aux, ArrivalExpansion.series]

private noncomputable def coloredSlots (w : Window) (u b : ℕ) :=
  ArrivalExpansion.slots w u b 2 (Paired.Duty.erased w).ty w.y ++
    ArrivalExpansion.slots w u b 3 (Paired.Duty.erased w).tz w.z

private theorem free_entry (u b q free : ℕ) (w : Window) (h : free+w.y+w.z ≤ q)
    (n e : ℕ) :
    slotVec q free w.y w.z w.ty w.tz (num u b) (den u b / 4096) n e =
      ArrivalExpansion.entry q (⟨free,num u b,num u b⟩ :: coloredSlots w u b) n e := by
  let v := { w with k := q-free-w.y-w.z, x := 0 }
  have hf : q-v.k-v.x-v.y-v.z = free := by
    simp only [v]
    omega
  have eq := slotVec_incomingWord u b q v n e
  rw [hf, incomingWord_expansion, ArrivalExpansion.groups, hf, last_to_first] at eq
  exact eq

/-- Each new entry depends on at most three old entries. Both free-slot
arrival weights use the unscaled numerator. -/
theorem slotVec_free_succ (u b q free : ℕ) (w : Window) (n e : ℕ)
    (hy : w.y = 0 → (Paired.Duty.erased w).ty = 0)
    (hz : w.z = 0 → (Paired.Duty.erased w).tz = 0)
    (hc : free+w.y+w.z < q) (he : e ≤ n) (hn : n ≤ q) :
    slotVec q (free+1) w.y w.z w.ty w.tz (num u b) (den u b / 4096) n e =
      ArrivalExpansion.advance (num u b) (num u b)
        (slotVec q free w.y w.z w.ty w.tz (num u b) (den u b / 4096)) n e := by
  have total : slotCount (coloredSlots w u b) = w.y + w.z := by
    unfold coloredSlots
    rw [slot_append, slot_total _ _ _ _ _ _ hy, slot_total _ _ _ _ _ _ hz]
  have vec : slotVec q free w.y w.z w.ty w.tz (num u b) (den u b / 4096) =
      ArrivalExpansion.entry q (⟨free,num u b,num u b⟩ :: coloredSlots w u b) := by
    funext i j
    exact free_entry u b q free w hc.le i j
  rw [free_entry u b q (free+1) w (by omega), vec]
  exact entry_succ q (num u b) (num u b) free (coloredSlots w u b) n e (by rw [total]; omega) he hn

#print axioms slotVec_free_succ
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
