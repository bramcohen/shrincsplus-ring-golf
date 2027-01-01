import R9aSearchRootAdvance2752
import SignLogA5RootExit2752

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

open Stores.OwnerOffer (Snapshot)
open Stores.OwnerOffer.Callback (Resume)
open Stores.Owner.LogRows (scanning)
open TopSeek (field)

open TopSeek (Write incWord)
open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source peer count)
variable {b d : MachineState}

structure ExitLaneAcross (x : Duo) (h : Height) (c : ℕ → ℕ) (s u : MachineState) : Prop where
  active : Stores.Owner.Heap.Active h u c
  control : ControlAcross x u
  pc : u.pc = h.seek
  ptr : u.getReg .x4 = framePtr 1
  twins : u.getReg .x26 = s.getReg .x26
  space : Spacing h u
  heads : HeadRoom s → HeadRoom u

theorem exitLaneAcross (eq : h = height x.p) (a : Reload.Lane h s) (ports : TopHash.Ports s)
    (space : Spacing h s) (run : LogHeads.Scan.Result (scanning h s) u)
    (off : OffCursor s u) (wr : Write u b (incWord u))
    (pc : b.pc = h.seek) (inv : Inventory h b c) : ExitLaneAcross x h c s b := by
  have node : u.getReg .x4 = 0x101040 :=
    (run.regs .x4 (by unfold scratch; decide)).trans a.caller.scan.root
  have off' := (advanced node wr).1
  have keep (r : Reg) (ok : r ∈ [.x2,.x3,.x5,.x6,.x7,.x10,.x11,.x12,.x26,.x27]) :
      b.getReg r = s.getReg r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    have first := run.regs r (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    have last := wr.regs r (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact last.trans first
  have link := a.caller.link
  rw [show rootTree h = x.caller by rw [eq]; exact x.rootTree_eq] at link
  refine ⟨⟨inv,(keep _ (by decide)).trans a.caller.stack,(keep _ (by decide)).trans a.caller.parent,
    (keep _ (by decide)).trans a.row.paid,(keep _ (by decide)).trans ports.mode,
    (keep _ (by decide)).trans ports.src,(keep _ (by decide)).trans ports.bytes,
    (keep _ (by decide)).trans ports.dst,(keep _ (by decide)).trans ports.radix⟩,
    ⟨(keep _ (by decide)).trans a.caller.ctrl,?_⟩,pc,wr.frame.trans node,keep _ (by decide),
    (space.update (offUpdate off)).update (offUpdate off'),?_⟩
  · exact (off' _ (by decide)).trans ((off _ (by decide)).trans link)
  · exact fun heads => headUpdate (headUpdate heads (offUpdate off)) (offUpdate off')

structure RootExitAcross (x : Duo) (h : Height) (A c : ℕ → ℕ) (u v : MachineState) : Prop where
  rest : Resting h A c u v 0
  heads : HeadRoom u
  twins : v.getReg .x26 = u.getReg .x26
  more : Stores.OwnerOffer.count u ≠ 0
  lanes : ∃ s t, ExitLaneAcross x h c s u ∧ ExitLaneAcross x h c t v

theorem RootCarry.exitAcross (a : RootCarry h s t n) (eq : h = height x.p)
    (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v b d) (rest : Resting h A c s t 1) : RootExitAcross x h A c b d := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have left := exitLaneAcross eq st.left a.left a.space scan.out.left f moved.left moved.pc moved.inv.left
  have right := exitLaneAcross eq st.right a.right a.other scan.out.right g moved.right moved.pc' moved.inv.right
  refine ⟨a.restAcross small draw st scan moved rest,left.heads a.heads,
    right.twins.trans (st.twins.trans left.twins.symm),?_,s,t,left,right⟩
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  rw [(cursorStable (advanced node moved.left).1).quiet.number,(cursorStable f).quiet.number]
  exact st.more

#print axioms ExitLaneAcross
#print axioms exitLaneAcross
#print axioms RootExitAcross
#print axioms RootCarry.exitAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
