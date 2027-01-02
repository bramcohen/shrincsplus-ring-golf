import Uniform2752WitnessSlots
import Uniform2752FinalPProductStore

/-! Statement and proofs.

New module: the slot masses used with `group_all` (`Uniform2752QuietAllSlots`) multiply to the
witness denominator times the pending refund.
`slotMass w h`: `minHistoryMass` on a `history` slot, `39/40 (u-1) 2^44` on a `quiet` slot and on the
first slot of a pair (`MU`), `2^40` on a `pinned4` slot and on the second slot of a pair (`Mb`),
where `u - 1 = Event.width k - 1` as in `witnessDen`.
`slotMass_prod`: for `PairShape w` (in particular for a valid witness, `pairShape_of_valid`),
`∏ h, slotMass w h = witnessDen k w * (39/40)^witnessNPend w`.
`rho_mul`: `rho * (39/40) = 1`, so `rho^witnessNPend w * ∏ h, slotMass w h = witnessDen k w`
(`rho_pow_slotMass_prod`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
noncomputable section

variable {k : Fin 3} {q j : ℕ}

def slotMass (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) (h : Fin q) : ℚ :=
  let md := w.2.2.1 h
  let u1 : ℚ := ((Event.width k - 1 : ℕ) : ℚ)
  if md = SlotModeV2.history then (minHistoryMass k j (w.2.2.2.1 h) (w.2.1 h).toStatus : ℚ)
  else if md = SlotModeV2.quiet then 39/40 * u1 * 2^44
  else if md = SlotModeV2.pinned4 then 2^40
  else if ∃ m, md = SlotModeV2.pairFst m then 39/40 * u1 * 2^44
  else if ∃ m, md = SlotModeV2.pairSnd m then 2^40
  else 1

theorem rho_mul : rho * (39/40) = 1 := by
  unfold rho; norm_num

/-- The pair-member slots are as many as the active pairs. -/
theorem card_first (w : WitnessV2 k q j) (hw : PairShape w) :
    (univ.filter fun h => ∃ m, w.2.2.1 h = SlotModeV2.pairFst m).card = (activePairSlots w).card := by
  have e : (univ.filter fun h => ∃ m, w.2.2.1 h = SlotModeV2.pairFst m) =
      univ.biUnion (firstSlots w) := by
    ext h; simp [firstSlots]
  have one : ∀ m, (firstSlots w m).card = if m ∈ activePairSlots w then 1 else 0 := by
    intro m
    rcases hw m with ⟨e1, _⟩ | ⟨a, _, _, e1, _⟩
    · rw [if_neg (by rw [mem_active, e1]; simp), e1, card_empty]
    · rw [if_pos (by rw [mem_active, e1]; simp), e1, card_singleton]
  rw [e, card_biUnion, sum_congr rfl fun m _ => one m, sum_boole, filter_mem_eq_inter, univ_inter]
  · simp
  intro m _ m' _ hne
  refine disjoint_left.mpr fun h h1 h2 => hne ?_
  rw [mem_first] at h1 h2
  rw [h1] at h2
  simpa [SlotModeV2.pairFst] using h2

theorem card_second (w : WitnessV2 k q j) (hw : PairShape w) :
    (univ.filter fun h => ∃ m, w.2.2.1 h = SlotModeV2.pairSnd m).card = (activePairSlots w).card := by
  have e : (univ.filter fun h => ∃ m, w.2.2.1 h = SlotModeV2.pairSnd m) =
      univ.biUnion (secondSlots w) := by
    ext h; simp [secondSlots]
  have one : ∀ m, (secondSlots w m).card = if m ∈ activePairSlots w then 1 else 0 := by
    intro m
    rcases hw m with ⟨e1, e2⟩ | ⟨a, _, _, e1, e2⟩
    · rw [if_neg (by rw [mem_active, e1]; simp), e2, card_empty]
    · rw [if_pos (by rw [mem_active, e1]; simp), e2, card_singleton]
  rw [e, card_biUnion, sum_congr rfl fun m _ => one m, sum_boole, filter_mem_eq_inter, univ_inter]
  · simp
  intro m _ m' _ hne
  refine disjoint_left.mpr fun h h1 h2 => hne ?_
  rw [mem_second] at h1 h2
  rw [h1] at h2
  simpa [SlotModeV2.pairSnd] using h2

theorem slotMass_prod (w : WitnessV2 k q j) (hw : PairShape w) :
    ∏ h, slotMass k w h = (witnessDen k w : ℚ) * (39/40 : ℚ) ^ witnessNPend w := by
  set u1 : ℚ := ((Event.width k - 1 : ℕ) : ℚ)
  set mode := w.2.2.1
  let sf : Fin q → ℚ := fun h =>
    if mode h = SlotModeV2.history then (minHistoryMass k j (w.2.2.2.1 h) (w.2.1 h).toStatus : ℚ)
    else if mode h = SlotModeV2.quiet then u1 * 2^44
    else if mode h = SlotModeV2.pinned4 then 2^40
    else 1
  let iq : Fin q → ℕ := fun h => if mode h = SlotModeV2.quiet then 1 else 0
  let i1 : Fin q → ℕ := fun h => if ∃ m, mode h = SlotModeV2.pairFst m then 1 else 0
  let i2 : Fin q → ℕ := fun h => if ∃ m, mode h = SlotModeV2.pairSnd m then 1 else 0
  have point : ∀ h, slotMass k w h =
      sf h * (39/40 : ℚ) ^ iq h * (39/40 * u1 * 2^44) ^ i1 h * (2^40 : ℚ) ^ i2 h := by
    intro h
    simp only [slotMass, sf, iq, i1, i2]
    rcases hmd : mode h with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨m | m⟩⟩⟩ <;>
      simp [SlotModeV2.history, SlotModeV2.quiet, SlotModeV2.pinned4, SlotModeV2.pairFst,
        SlotModeV2.pairSnd, mode] at hmd ⊢ <;> simp [hmd] <;> ring
  have den : (witnessDen k w : ℚ) =
      (∏ h, sf h) * (u1 * 2^44 * 2^40) ^ (activePairSlots w).card := by
    unfold witnessDen
    push_cast [-Nat.cast_tsub]
    congr 1
    refine prod_congr rfl fun h _ => ?_
    simp only [sf, mode, u1]
    split_ifs <;> push_cast [-Nat.cast_tsub] <;> rfl
  have cq : ∑ h, iq h = (univ.filter fun h => mode h = SlotModeV2.quiet).card := by
    simp only [iq, sum_boole, Nat.cast_id]
  have c1 : ∑ h, i1 h = (activePairSlots w).card := by
    simp only [i1, sum_boole, Nat.cast_id]; exact card_first w hw
  have c2 : ∑ h, i2 h = (activePairSlots w).card := by
    simp only [i2, sum_boole, Nat.cast_id]; exact card_second w hw
  rw [prod_congr rfl fun h _ => point h, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, cq, c1, c2, den]
  have key : ∀ a : ℕ, (39/40 * u1 * 2^44 : ℚ) ^ a * (2^40 : ℚ) ^ a =
      (u1 * 2^44 * 2^40) ^ a * (39/40 : ℚ) ^ a := fun a => by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  unfold witnessNPend
  rw [pow_add]
  simp only [mode]
  generalize (activePairSlots w).card = a
  generalize (univ.filter fun h => w.2.2.1 h = SlotModeV2.quiet).card = nq
  linear_combination ((∏ h, sf h) * (39/40 : ℚ) ^ nq) * key a

theorem rho_pow_slotMass_prod (w : WitnessV2 k q j) (hw : PairShape w) :
    rho ^ witnessNPend w * ∏ h, slotMass k w h = (witnessDen k w : ℚ) := by
  rw [slotMass_prod w hw, mul_left_comm, ← mul_pow, rho_mul, one_pow, mul_one]

end
end Uniform2754.ChainDetailed.Product
