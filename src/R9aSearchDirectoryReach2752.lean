import R9aSearchDescriptorReach2752
import SignLogA5DirectoryReach2752

/-! See R9aTraversal2752.md. -/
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
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Duo}
  {xs ys : List Word} {q : Word}

theorem Directory.reachAcross (dir : Directory A c l r) (a : Evidence A c L l r ys)
    (path : ReachAcross x h c q l r ys s t xs) : Directory A c s t := by
  induction path with
  | start => exact dir
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have old := a.reachAcross before
    have now := old.toSound.off f g scan.frames
    have size : 3 < h.count := by cases h <;> decide
    exact (ih.off old.book.left f g).high now.book.left
      (fun k child => BitVec.eq_of_toNat_eq
        ((Transfer.callbackAcross left gl).limit (i := k) (by omega) (by omega)))
      (fun z hz => callbackHeap left z (by omega))
      (fun z hz => callbackHeap right z (by omega))

theorem Directory.emptyAcross {i j : MachineState} (dir : Directory A c s t)
    (lay : Layout h A c s) (st : BucketState h c s t [] q)
    (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : Directory A c i j := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  exact (dir.off lay f g).off (lay.off f scan.frames.left)
    (advanced node moved.left).1 (advanced node' moved.right).1

theorem bucketDirectoryAcross {a b : MachineState} {B : ℕ}
    (f : Starting x a b)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (ctx : Context h x.p l r) (dir : Directory A c l r)
    (empty : ∀ {s t u v i j}, ReachAcross x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j → Context h x.p i j → Directory A c i j →
      pairBudget x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudget x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply bucketContextAcross f eq room held st live ctx
  intro s t u v i j path now scan moved keep sound next
  exact empty path now scan moved keep sound next
    ((dir.reachAcross live path).emptyAcross (live.reachAcross path).book.left now scan moved)

#print axioms Directory.reachAcross
#print axioms Directory.emptyAcross
#print axioms bucketDirectoryAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
