import SignLogCapChildReloadHeld2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.OwnerTip (w)
open TopSeek (first word)
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {s t : MachineState} {H i r j n : Nat} {L : Layout H} {P : Word → Prop}

theorem drawAddress {a : Word} (start : first t (t.getReg .x4) = a)
    (step : (word t (TopSeek.field t 20) 24).toNat / 2 = j) :
    returnedDraw t = a + BitVec.ofNat 64 (32*j) := by
  rw [returnedDraw,start]
  apply congrArg (a + ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  simp only [show 2^1 = (2 : Nat) by decide,step,show 2^5 = (32 : Nat) by decide,Nat.mul_comm j]

theorem tipDraw (start : first t (t.getReg .x4) = w (L.base r))
    (step : (word t (TopSeek.field t 20) 24).toNat / 2 = j)
    (tip : Held P t 0 (w (L.slot r j))) : Held P t 0 (returnedDraw t) := by
  rw [drawAddress start step,← BitVec.ofNat_add]
  exact tip

theorem deepDraw (start : TopHash.start t = TopHash.start s)
    (step : (word t (TopSeek.field t 20) 24).toNat / 2 = j)
    (table : HT3.Matched.Table s j n)
    (child : Held P t i (TopHash.slot s)) : Held P t i (returnedDraw t) := by
  have firstEq : first t (t.getReg .x4) = TopHash.start s := start
  have eq : TopHash.start s + BitVec.ofNat 64 (32*j) = TopHash.slot s := by
    have count := table.count
    have bound := (TopHash.slot s).isLt
    have fit : (BitVec.ofNat 64 (32*j)).toNat = 32*j := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt (by omega),fit,count]
  rw [drawAddress firstEq step,eq]
  exact child

theorem peerDraw (start : first t (t.getReg .x4 ^^^ 64) = w (L.base r))
    (peer : Held P t i (w (L.slot r n))) : Held P t i (returnedPeer t n) := by
  rw [returnedPeer,start,← BitVec.ofNat_add]
  exact peer

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
