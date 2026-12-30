import SignLogCapPairSharp2752
import SignLogCapPairCut2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
open OwnerMatched (request)
open LogHeads (Agree)
set_option autoImplicit false

def frameAddr (i : Nat) : Word := BitVec.ofNat 64 (0x101000 + 64*i)

structure InstalledParent (s : MachineState) (i : Nat) : Prop where
  active : 2 ≤ i ∧ i < 128
  node : s.getReg .x4 = frameAddr i
  parent : LogHeads.Append.parent s = frameAddr (i/2)
  root : s.getReg .x6 = 0x101040

variable {i n m : Nat} {s : MachineState} {l : Tree}

theorem frameAddr_nat (hi : i < 128) : (frameAddr i).toNat = 0x101000 + 64*i := by
  rw [frameAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem InstalledParent.bounds (a : InstalledParent s i) :
    0x101000 ≤ (s.getReg .x4).toNat ∧ (s.getReg .x4).toNat < 0x104000 := by
  rw [a.node,frameAddr_nat a.active.2]
  have := a.active
  omega

theorem InstalledParent.deep (a : InstalledParent s i) (hi : 4 ≤ i) :
    TopHash.parent s ≠ s.getReg .x6 := by
  have fit := a.bounds
  have al : (s.getReg .x4).toNat % 8 = 0 := by
    rw [a.node,frameAddr_nat a.active.2]; omega
  rw [← LogHeads.StoreSite.parent_bridge s al (by omega),a.parent,a.root]
  intro eq
  have := a.active
  have e := congrArg BitVec.toNat eq
  rw [frameAddr_nat (by omega)] at e
  change _ = 0x101040 at e
  omega

theorem InstalledParent.near (a : InstalledParent s i) (hi : i < 4) :
    LogHeads.Append.parent s = s.getReg .x6 := by
  have := a.active
  rw [a.parent,a.root,show i/2 = 1 by omega]
  rfl

theorem InstalledParent.run (a : InstalledParent s i) (hi : 4 ≤ i)
    (h : Hash) (pc : s.pc = loc l.seek 90)
    (pair : TopHash.PairReady s) (table : HT3.Matched.Table s n m) :
    ∃ t k tw, Prefix image h ownerStop s t k ∧ TracePrefix h ownerStop s t k [request s] ∧
      k ≤ 7*n+55 ∧ LogHeap.Logical.Stored s t (h (request s)) n m tw ∧
      LogHeap.Logical.TwinSpec s (h (request s)) n tw ∧
      ∃ r, OwnerMatched.Inserted l.seek 90 s r (h (request s)) n m ∧ Agree r t := by
  have := a.bounds
  exact OwnerPair.nonroot_stored h pc pair table (a.deep hi) (by omega)

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
