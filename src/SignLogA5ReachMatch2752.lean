import SignLogA5ReachPair2752
import SignLogA5ReachTwin2752
import SignLogA5ReachRows2752
import SignLogA5DeepReturn2752

/-! Physical deep match on the capped dispatch. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open OwnerMatched (request)
open Issue (Prefix TracePrefix ownerStop)
open Uniform2752.Digest (Place)
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open TopSeek (loc)
open PathWindow (layout_agree stored_agree)
open PathWindow.OwnerPair (physicalCall reply_new physicalScan scanned_restore charge_le')
open PathWindow.Matched (restore_agree)

open RowWindow (Charge)
theorem chargedMatch (oracle : Hash) (pc : s.pc = loc h.seek 90)
    (ready : TopHash.PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat)
    (mode : s.getReg .x7 = 0) :
    ∃ t tw, Charge oracle s t 1 (7*n+72) ∧
      t.pc = loc h.seek 18 ∧ Stored s t (oracle (request s)) n m tw ∧
      TwinSpec s (oracle (request s)) n tw := by
  rw [← ownerSeek h] at pc ⊢
  have call := physicalCall oracle pc ready
  obtain ⟨v,u,reply,quiet,upc,f,r,A⟩ := reply_new pc ready table deep (oracle (request s))
  obtain ⟨x,_⟩ := quiet.sound oracle
  obtain ⟨t,k,last,_,bound,steps,done⟩ := physicalScan oracle upc (layout_agree A f.layout)
  obtain ⟨tw,out,first,ins⟩ := OwnerMatched.insert_sharp table f r (scanned_restore A done) low
  have next := ins.pc
  rw [OwnerMatched.destination,mode,if_pos rfl] at next
  have cap := charge_le' (u.getReg .x7)
  have tail : Charge oracle (writeHash (TopHash.pairState s (PathWindow.OwnerPair.codeBase (rootTree h))) (oracle (request s))) t 0 (51+(k+TopTwins.charge (u.getReg .x7))) :=
    ⟨fun _ ok => .steps (reply.trans steps) (.next ok),_,x.trans last,by omega⟩
  exact ⟨t,tw,(call.trans tail).weaken (by omega),
    (restore_agree v t).pc.trans next,stored_agree out (restore_agree v t),first⟩

#print axioms chargedMatch
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
