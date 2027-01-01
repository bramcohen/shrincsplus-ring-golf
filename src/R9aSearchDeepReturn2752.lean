import R9aSearchScanCut2752
import SignLogA5DeepReturn2752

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

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Duo} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}
open Stores.Owner.Lazy (source)
open TopSeek (loc)

theorem Returned.controlAcross (a : Returned h A c s u j n k) (ctrl : ControlAcross x s) : ControlAcross x u := by
  obtain ⟨_,_,_,d⟩ := a.write
  exact ⟨(d.out.regs .x3 (by decide)).trans ctrl.ctrl,a.link.trans ctrl.link⟩

theorem BothAcross.fresh (w : BothAcross x A c L s t) (deep : 1 < j)
    (sup : Supplied h c s t j n) (spine : Spine h c s t j) (rest : Resting h A c s t j)
    (pc : s.pc = loc h.seek 18) (pc' : t.pc = loc h.seek 18)
    (ptr : s.getReg .x4 = framePtr (source j n)) (ptr' : t.getReg .x4 = framePtr (source j n)) :
    NewRowAcross x A c L s t j n :=
  ⟨w,deep,sup.hi,sup.room.resolve_left (by omega),sup.draw,sup.zero,sup.zero',
    readyAfter w.left sup.lo sup.hi sup.step sup.draw pc ptr,
    readyAfter w.right sup.lo sup.hi sup.other sup.draw pc' ptr',spine,rest⟩

theorem MatchCutAcross.deepReturn (cut : MatchCutAcross x A c L s t j n k r) (deep : 4 ≤ j)
    (held : Held a b s t) (ih : SmallerAcross x h a b B) (less : rank A c L s j - 40 < B) :
    WithinAcross x s t (rank A c L s j - 40) := by
  have w := cut.both
  obtain ⟨b₁,b₂,l,z⟩ := cut.rows
  obtain ⟨u,v,walk,ok,left,right,twins,desc⟩ :=
    w.ctx.desc.matchPair w.ok x.h l z deep cut.hi cut.draw cut.room w.twins
  have both : BothAcross x A (bump c j 1) L u v := by
    refine ⟨ok,⟨desc,w.ctx.data.move left.copy right.copy⟩,
      w.dir.deep w.ctx.desc w.space w.other deep left right,headUpdate w.heads left.update,
      left.active,right.active,left.space,right.space,left.controlAcross w.ctrl,right.controlAcross w.ctrl',
      twins,?_⟩
    rw [walk.left.quiet.number]; exact w.more
  obtain ⟨m,src,prev,last⟩ := cut.spine.pop cut.deep
  have next := both.fresh (by omega : 1 < j/2) (last.supplied src left.update right.update)
    (prev.returnTo src left.update right.update)
    (cut.rest.returnTo src left.update right.update
      (fun hi => deepRest left right ok.book cut.deep hi cut.draw))
    left.pc right.pc (by rw [left.ptr,← src]) (by rw [right.ptr,← src])
  have saved := l.hit.saved (Deep.rowLink h l.row)
  have cost := Reserve.chargeDeep w.ok.book.left ok.book.left deep cut.hi cut.draw
    saved.1 saved.2 left cut.room last.left src L
  have le : rank A (bump c j 1) L u (j/2) + suffix m 0 < B := by omega
  exact (ih le (walk.held held) (.fresh next)).prepend walk cost

#print axioms Returned.controlAcross
#print axioms BothAcross.fresh
#print axioms MatchCutAcross.deepReturn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
