import SignLogA5RootCarry2752

/-! See SignLogA5RootExit2752.md. -/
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

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}


open Stores.OwnerOffer (Snapshot)
open Stores.OwnerOffer.Callback (Resume)
open Stores.Owner.LogRows (scanning)
open TopSeek (field)

open TopSeek (Write incWord)
open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source peer count)
variable {b d : MachineState}

theorem incrementStep (x : Word) (step : x.toNat = n) (small : n+1 < 2^21) :
    (((x+1).truncate 32).zeroExtend 64).toNat = n+1 := by
  have one : (1 : Word).toNat = 1 := rfl
  have sum : (x+1).toNat = n+1 := by
    rw [BitVec.toNat_add_of_lt (by omega),one,step]
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,sum,Nat.mod_eq_of_lt (by omega)]

theorem rootWait (draw : Drawn c 1 n) (ptr : s.getReg .x4 = 0x101040)
    (step : (field s 24).toNat = n+1) (zero : field s 28 = 0) : Waiting s c 1 (n+1) := by
  have next : source 1 (n+1) = peer 1 n := by unfold source peer; omega
  have other : peer 1 (n+1) = source 1 n := by unfold source peer; omega
  rw [field,ptr] at step zero
  refine ⟨step,zero,?_,?_⟩
  · rw [next,draw.otherCount]; rfl
  · rw [other,draw.fromCount]; unfold count; omega

theorem RootCarry.rest (a : RootCarry h s t n) (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v b d) (rest : Resting h A c s t 1) : Resting h A c b d 0 := by
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  have step : (u.getReg .x13).toNat = n :=
    (congrArg BitVec.toNat ((scan.out.left.regs .x13 (by unfold scratch; decide)).trans
      st.left.step)).trans a.step
  have next : (field b 24).toNat = n+1 := by
    rw [(advanced node moved.left).2.1]
    exact incrementStep _ step small
  exact (rest.empty st scan moved).fill (.idle
    (rootWait draw (moved.left.frame.trans node) next moved.zero)
    (rootWait draw (moved.right.frame.trans node') (by rw [moved.same]; exact next) moved.zero'))

#print axioms incrementStep
#print axioms rootWait
#print axioms RootCarry.rest
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
