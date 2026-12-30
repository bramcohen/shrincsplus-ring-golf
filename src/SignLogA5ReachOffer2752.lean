import SignLogA5ReachSelected2752

/-! Offer and resume on a single occupied pair. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Drawn)
open Stores.Owner.LogRows (off_frames)
open Attached.Route (height)
open Cache (Slot)
open Reserve (rank heapBlocks)
open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {x : Paid} {h : Height} {s a : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {n : ℕ} {q : Word}

open Alias29.U2752.LogCap.OwnerPass (Ready creditResume slots)
open Stores.OwnerOffer (Tree count Pair regs)
open Stores.OwnerOffer.Callback (Done Resume)
variable {u i : MachineState} {p : Word} {xs : List Word} {l : Tree} {answer : BitVec 256}

theorem afterResume (held : Held a a s s) (ready : Ready l s) (done : Done l s i answer)
    (go : Resume l s i) : Held a a i i ∧ slots i + 1 = slots s := by
  have ne : i.pc ≠ l.link := by
    rw [go.pc]; split <;> cases l <;> decide
  cases done.exit with
  | stop _ back => exact False.elim (ne back.1)
  | last _ _ back => exact False.elim (ne back.1)
  | veto _ _ back => exact False.elim (ne back.1)
  | select _ _ back _ => exact False.elim (ne back.1)
  | resume zero _ _ =>
    obtain ⟨_,dec,lim⟩ := creditResume (j := 0) ready done zero held.small (by decide)
      (fun _ => by decide)
    exact ⟨held.move (.callback done.frame) (.callback done.frame) rfl rfl lim,dec⟩

theorem atPair (held : Held a a s s) (st : BucketState h c s s (p::xs) q)
    (scan : RootScan x.h x.p h c s s u u (p::xs) q) :
    Charge x.h u (atOffer h u) 0 5 ∧ StableWords s (atOffer h u) ∧
    Ready (rootTree h) (atOffer h u) := by
  have caller := st.left.caller
  have pc : u.pc = h.seek+176 := scan.pc.trans (if_neg (by simp))
  have post := caller.post scan.out.left (scan.out.off caller.scan.root).1
  have steps := offerSteps pc post.1
  have pre := Issue.OwnerExit.stopped x.h steps (by rw [post.2.pc]; cases h <;> decide)
  obtain ⟨walk,roots,left,_⟩ := scan.offer caller caller st.drawn rfl rfl rfl rfl
  have stable := scan.walk.left.trans walk.left
  have keep := held.quiet stable.quiet stable.quiet
  have pair : Pair (regs (atOffer h u)) :=
    ⟨roots.first.entry roots.inv.left,roots.second.entry roots.inv.left⟩
  have more : count (atOffer h u) ≠ 0 := by rw [stable.quiet.number]; exact st.more
  exact ⟨⟨fun _ ok => .steps steps (.next ok),5,pre,le_rfl⟩,stable,
    left.pc,left.ctrl,left.link,left.stack,more,pair,fun m hm n hn => keep.ltables.1 m hm n hn⟩

#print axioms afterResume
#print axioms atPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
