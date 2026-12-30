import SignLogCapOwnerClose2752
import SignHT0Return

/-! The callback preserves every word needed by the retry continuation.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
open Signer.Scan
open Stores.OwnerOffer (Outside)
open Stores.OwnerOffer.Callback (Away)
open OwnerStart (saved Retry)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)

def Protected (x : Word) : Prop :=
  x.toNat < 0x18f8 ∨ (0x10000 ≤ x.toNat ∧ x.toNat < 0x40000) ∨
  (0x50040 ≤ x.toNat ∧ x.toNat < 0x60000) ∨ x.toNat = 0x70010 ∨
  (0x70c98 ≤ x.toNat ∧ x.toNat < 0x710e0) ∨ 0xff6000 ≤ x.toNat

theorem saved_protected {x : Word} (hx : saved x) : Protected x := by
  unfold Protected
  rcases hx with (((w|path|seed|pack)|cell)|region|rfl|rfl|rfl)
  · rcases w with w|high
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at w
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · omega
  · unfold SavedPath.region at path
    omega
  · rcases seed with rfl|rfl <;> decide
  · have := pack.bounds
    omega
  · have := cell.bounds
    omega
  · rcases region with a|b|⟨i,hi,rfl⟩
    · omega
    · omega
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  all_goals decide

theorem protected_away {x : Word} (hx : Protected x) : Away x ∧ x ≠ 0x2008 := by
  unfold Protected at hx
  unfold Away Stores.OwnerOffer.Outside
  have pad : x ≠ 0x18f8 := by rintro rfl; exact absurd hx (by decide)
  have pos : x ≠ 0x2008 := by rintro rfl; exact absurd hx (by decide)
  exact ⟨⟨by omega,by omega,by omega,pad⟩,pos⟩

variable {z tree s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place}

theorem retry_callback (r : Retry z tree h mark fs i j p s)
    (frame : ∀ x, Away x → x ≠ 0x2008 → t.getMem x = s.getMem x) :
    Retry z tree h mark fs i j p t := by
  apply r.move
  intro x hx
  obtain ⟨a,b⟩ := protected_away (saved_protected hx)
  exact frame x a b

#print axioms saved_protected
#print axioms protected_away
#print axioms retry_callback
end Alias29.U2752.LogCap.OwnerWalk
