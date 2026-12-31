import SignUpperStartup
import SignLogA5Seek2752
import SignLogA5Offers2752
import SignLogCapTables2752

/-! The fixed count bank and normalized start memory. See NonceIsolatedStart2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

namespace Isolated

theorem countBank : ∃ c, LogCap.HasCounts c := by
  obtain ⟨t,_,_,_,_,_,counts⟩ := Signer.Counts.run
    (s := initialMachine.setPC 4332) rfl (fun _ _ _ => rfl)
  obtain ⟨u,_,row⟩ := Signer.Narrow.run counts.pc
  exact ⟨u,allCounts.from_rows counts row (fun _ _ => rfl)⟩

def reset (c v : MachineState) (p : Place) (y : ℕ) : MachineState where
  pc := 0
  regs _ := 0
  mem x :=
    if 0x10000 ≤ x.toNat ∧ x.toNat < 0x40000 then c.getMem x
    else if 0xff6000 ≤ x.toNat then v.getMem x
    else if x.toNat = 4320 then BitVec.ofNat 64 (Packets.pos p)
    else if x.toNat = 4328 then BitVec.ofNat 64 p.1.val
    else if x.toNat = 4376 then (height p).value
    else if x.toNat = 0x18f0 then BitVec.ofNat 64 y
    else 0

variable (c v : MachineState) (p : Place) (y : ℕ)

theorem counts (ok : LogCap.HasCounts c) : LogCap.HasCounts (reset c v p y) := by
  apply allCounts.preserve ok
  intro x hx
  simp only [reset,MachineState.getMem,if_pos hx.bounds]

theorem high : Stores.Menu.High v (reset c v p y) := by
  intro x hx
  have out : ¬ (0x10000 ≤ x.toNat ∧ x.toNat < 0x40000) := by omega
  simp only [reset,MachineState.getMem,if_neg out,if_pos hx]

theorem fields : OfferAt p (reset c v p y) := by
  constructor
  · change (BitVec.ofNat 64 p.1.val).toNat = p.1.val
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := p.1.isLt; omega)]
  · change (BitVec.ofNat 64 (Packets.pos p)).toNat = Packets.pos p
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := Packets.pos_lt p; omega)]

theorem carry (hy : y < 2^64) : ((reset c v p y).getMem 0x18f0).toNat = y := by
  change (BitVec.ofNat 64 y).toNat = y
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy]

theorem blank (x : Word)
    (region : (8192 ≤ x.toNat ∧ x.toNat < 10000) ∨
      (0x44000 ≤ x.toNat ∧ x.toNat < 0x48000) ∨
      (0x70018 ≤ x.toNat ∧ x.toNat < 0x70480)) :
    (reset c v p y).getMem x = 0 := by
  simp only [reset,MachineState.getMem]
  split_ifs <;> first | rfl | omega

theorem parameters (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    Stores.Menu.Parameters (reset c (initialState legacy2752 .sign input) p y) := by
  apply Stores.Menu.Parameters.of_loaded input (high _ _ _ _)
  intro j hj
  have z : (reset c (initialState legacy2752 .sign input) p y).getMem 5120 = 0 := rfl
  unfold Signer.MenuMiss.degree
  rw [z]
  interval_cases j <;> decide

#print axioms countBank
#print axioms counts
#print axioms high
#print axioms fields
#print axioms carry
#print axioms blank
#print axioms parameters
end Isolated
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
