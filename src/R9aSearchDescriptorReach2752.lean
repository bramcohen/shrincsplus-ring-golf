import R9aSearchDescriptorMoves2752
import SignLogA5DescriptorReach2752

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

theorem copyAnswerAcross (f : answeredAcross x h s u) : KeptCopy s (reload h u) := by
  unfold answeredAcross at f
  have keep := callbackCopy f.frame
  exact ⟨fun z hz => keep.inputs z hz,fun z lo hi => keep.labels z lo hi⟩

theorem Context.reachAcross (d : Context h x.p l r) (path : ReachAcross x h c q l r ys s t xs) :
    Context h x.p s t := by
  induction path with
  | start => exact d
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have step := ih.off f g
    exact ⟨step.desc.move (.callbackAcross left gl) (.callbackAcross right gr),
      step.data.move (copyAnswerAcross left) (copyAnswerAcross right)⟩

theorem Context.emptyAcross {i j : MachineState} (d : Context h x.p s t)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : Context h x.p i j := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  exact (d.off f g).off (advanced node moved.left).1 (advanced node' moved.right).1

theorem bucketContextAcross {a b : MachineState} {B : ℕ}
    (f : Starting x a b)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (ctx : Context h x.p l r)
    (empty : ∀ {s t u v i j}, ReachAcross x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j → Context h x.p i j →
      pairBudget x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudget x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply bucketReadsAcross f eq room held st live
  intro s t u v i j path now scan moved keep sound
  exact empty path now scan moved keep sound ((ctx.reachAcross path).emptyAcross now scan moved)

#print axioms copyAnswerAcross
#print axioms Context.reachAcross
#print axioms Context.emptyAcross
#print axioms bucketContextAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
