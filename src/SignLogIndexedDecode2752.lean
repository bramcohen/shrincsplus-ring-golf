import SignLogIndexedScan2752
import SignLogAttached2752

/-! See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest Alias29.SignRetry Alias29.Images
open Alias29.U2752.Signer.Scan
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Alias29.U2752.SignerLog.History (im)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s t : MachineState} {h : Hash} {n i j : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {fs : History Place}

open SaltWire (seed message block)
open SaltWire.Machine (low high)

theorem ScanAt.salt_words (ready : ScanAt entry tree h mark fs i j s)
    (index : i = 2^25 - (n+1)) (a : BitVec 256) :
    let salt := Loop.nonce (Loop.baseOf entry h) (2^25) n
    (reply s a).getMem 4104 = BitVec.ofNat 64 salt.val ∧
    (reply s a).getMem 4112 = BitVec.ofNat 64 (salt.val / 2^64) := by
  intro salt
  have eq : block entry 3 (low (copied s)) (high (copied s)) = message entry salt := by
    have count : (copied s).getReg .x18 = BitVec.ofNat 64 (2^25 - (n+1)) := by
      change s.getReg .x25 + 0#64 = _
      rw [BitVec.add_zero, ready.ix,index]
    have same := SaltWire.stream_eq entry (h (seed entry)) (BitVec.ofNat 64 (2^25 - (n+1)))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show 2^25 - (n+1) = 2^25 - 1 - n by omega] at same
    unfold high low
    rw [count, show (copied s).getReg .x8 = _ from ready.lo,
      show (copied s).getReg .x9 = _ from ready.hi,
      show 2^25 - (n+1) = 2^25 - 1 - n by omega]
    exact same
  have lo := congrArg (fun q : Query => unpackWord q.2 1) eq
  have hi := congrArg (fun q : Query => unpackWord q.2 2) eq
  simp only [message, block, query_word 1 (by decide) _ (show 1 < 8*1 by decide)] at lo
  simp only [message, block, query_word 1 (by decide) _ (show 2 < 8*1 by decide)] at hi
  exact ⟨lo, hi⟩


/-- The actual visit prefix. The paid counter increment cannot wrap,
including when there is no slot left for a retry. -/
theorem ScanAt.attached (live : ScanAt entry tree h mark fs i j s)
    (select : Phys.selectPhys mark fs a = some p)
    (pay : Paying s t i a p) :
    ∃ u, Steps im t 310 424 u ∧ AttachedEntry entry h s u (2^25-(i+1)) (26-(j+1)) a p := by
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  obtain ⟨u,run,_,pc,ub,row,pair,bit,ix,paid,lo,hi⟩ := Stores.to_attached' pay.pc base
  have raw : t.getMem 4160 = a.extractLsb' 0 64 :=
    (pay.memory _).trans ((call live).answer a 0 (by decide))
  have pick := (Phys.selectPhys_some select).1
  have active := live.live
  unfold Active at active
  obtain ⟨low, high⟩ := live.salt_words (n := 2^25-(i+1)) (by omega) a
  refine ⟨u,run,pc,ub,row.trans pay.row,pair.trans pay.pair,bit.trans pay.bit,?_,?_,
    ⟨lo.trans ((pay.memory _).trans low), hi.trans ((pay.memory _).trans high)⟩,
    Stores.decoded' pay.pc base run pay.args pick raw,
    fun x hx => (Stores.attached_frame' pay.pc base run x hx).trans (pay.memory x)⟩
  · rw [ix,pay.counter,show 2^25 - (2^25-(i+1)) = i+1 by omega]
  · have bound := live.paid
    rw [paid, pay.outside _ (by unfold Alias29.U2752.Signer.Scan.Outside; decide), BitVec.toNat_add,
      show (1 : Word).toNat = 1 from rfl]
    omega

#print axioms ScanAt.salt_words
#print axioms ScanAt.attached
end Alias29.U2752.LogCap
