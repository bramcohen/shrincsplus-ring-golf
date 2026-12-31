import SignLogCapChildPacketHeader2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel lowBits lowBits_val wire wire_injective width oldWidth)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

def Position (t : MachineState) : Prop := (t.getMem 4320).toNat < 2^48

theorem position {z tr s : MachineState} {mark : Mark} {p : Place} {fs : History Place}
    (src : Source z tr g mark fs i j p s) (start : Start z tr g mark fs i j p s t) :
    Position t := by
  have f := (sourceControlData src start).2
  unfold Position
  rw [f.pos]
  exact (SignerLog.Keys.pos_lt p).trans (by decide)

theorem tipTag (h : Height) (g : Hash) (t : MachineState) (j k : Nat) :
    (unpackWord (tipQuery h g t j k).2 0).toNat % 2^16 = 1280 := by
  unfold tipQuery
  dsimp only
  rw [query_word 1 (by decide) _ (by decide)]
  simp only [tipWords,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.or_mod_two_pow,
    Nat.shiftLeft_eq]
  rw [show ∀ a : Nat, a * 2^40 % 2^64 % 2^16 = 0 from fun a => by omega,
      show ∀ a : Nat, a * 2^41 % 2^64 % 2^16 = 0 from fun a => by omega]
  rfl

theorem tipOwner (pos : Position t) (hi : j < 2*h.count) (g : Hash) (k : Nat) :
    (unpackWord (tipQuery h g t j k).2 1).toNat =
      (t.getMem 4320).toNat + (j-h.count)*2^48 := by
  have w := (Heap.width h).2
  unfold Position at pos
  unfold tipQuery
  dsimp only
  rw [query_word 1 (by decide) _ (by decide)]
  simp only [tipWords,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j-h.count < 2^64 by omega),
    Nat.mod_eq_of_lt (show (j-h.count) <<< 48 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    nat_lor_eq_add_of_shift pos]

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
