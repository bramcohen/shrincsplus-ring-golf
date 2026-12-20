import Uniform2754CarrierSlotBlock

/-! An integer polynomial for the fractional packet suffix. At stop,
the unused ticket positions are padded to three factors of 2^40. -/
namespace Uniform2754.CarrierSlot
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {u : Rule} {t : ℕ → Ticks}

def packetPoly (u : Rule) (t : ℕ → Ticks) (b : ℕ) : ℕ → ℕ → ℕ[X]
  | 0,_ => 1
  | l+1,g => if g=0 then C (base^(l+1)) else
      ∑ k ∈ range u.cut, if k < b then 0 else
        block (u.rate k) (t k) 1 (fraction (u.capacity k) g)
          (packetPoly u t b l (g-u.capacity k))

theorem empty_packet (l : ℕ) :
    Envelope (tailView l) [⟨[],[],1⟩] (C (base^l)) := by
  have h : (tailView l).weight ⟨[],[],1⟩ ≤ ((base^l : ℕ) : ℚ) := by
    simp [tailView,units,price,returns]
  simpa [tailView,degree,pos,marks,early,returns] using single h

theorem packet_le (matchRate : Matches u t) (ok : u.valid) (b l g : ℕ) :
    Envelope (tailView l) (packets u b l g) (packetPoly u t b l g) := by
  induction l generalizing g with
  | zero => simpa [packets,packetPoly] using empty_packet 0
  | succ l ih =>
    rw [packets,packetPoly]
    by_cases e : g=0
    · rw [if_pos e,if_pos e]
      exact empty_packet _
    rw [if_neg e,if_neg e]
    apply ranges
    intro k hk
    by_cases lo : k < b
    · rw [if_pos lo,if_pos lo]
      exact empty _ _
    rw [if_neg lo,if_neg lo]
    exact ticket_block matchRate ok b l g k (Nat.pos_of_ne_zero e) hk (ih _)

def entryView (r : ℕ) : Readout Entry :=
  ⟨fun x => degree x.parts,fun x => (r.factorial : ℚ) * base^3 * x.ticket * units x.parts⟩

theorem finish_le (matchRate : Matches u t) (ok : u.valid) (j r g l : ℕ) (lim : l ≤ 3) :
    Envelope (entryView r) ((packets u j l g).map (finish j g l))
      (C (r.factorial * base^(3-l)) * packetPoly u t j l g) := by
  have eq : (base : ℚ)^(3-l) * (base : ℚ)^l = (base : ℚ)^3 := by
    rw [← pow_add,Nat.sub_add_cancel lim]
  have pre := (packet_le matchRate ok j l g).prefix (u:=entryView r)
    (finish j g l) 0 (r.factorial * base^(3-l)) (fun y _ => (Nat.zero_add _).symm)
  rw [pow_zero,mul_one] at pre
  apply pre
  intro y _
  apply le_of_eq
  simp only [tailView,entryView,finish,Nat.cast_mul,Nat.cast_pow]
  rw [← eq]
  ring

#print axioms finish_le
end
end Uniform2754.CarrierSlot
