import SignLogA5ReachIndexed2752

/-! Physical handoff to the first root bucket. See A5Reach2752.md. -/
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

open Stores.Owner.Lazy (source peer drawn)
open Stores.Owner.LogRows (Tagged rootTag common_tag scan_at)
open Stores.Owner.Heap (headPtr)
open TopSeek (field)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {q : Word}

open Stores.Owner.Heap (Active)
variable {x : Paid}

namespace Physical
open RowWindow (Charge)
open Reserve (heapBlocks rank)

theorem rootEnter (eq : h = height x.p) (d : Drawn c 1 n)
    (l : RootInput x h A s n) (ok : Sound A c L s s) (ctx : Context h x.p s s)
    (heads : HeadRoom s) (dir : Directory A c s s) (rest : Resting h A c s s 1)
    (more : Stores.OwnerOffer.count s ≠ 0) :
    ∃ u, Charge x.h s u 0 15 ∧ StableWords s u ∧ u.getReg .x2 = 0x18d0 ∧
      Update s u 1 0 ∧ RootBucket x h A c L u u n := by
  obtain ⟨u,go,f,one,left,ports⟩ := l.prepare eq ok.book.left d
  have a : OffCursor s u := fun z _ => congrFun f.mem z
  have pre := Issue.OwnerExit.stopped x.h go (by rw [f.pc]; cases h <;> decide)
  have next := ctx.off a a
  have tables := dir.off ok.book.left a a
  have live := ok.off a a (ok.book.same f.mem f.mem).frames
  have stable := cursorStable a
  have enough : Stores.OwnerOffer.count u ≠ 0 := by rw [stable.quiet.number]; exact more
  have sp := (f.regs .x2 (by decide)).trans l.stack
  refine ⟨u,⟨fun _ post => .steps go (.next post),15,pre,le_rfl⟩,stable,sp,offUpdate a,
    ⟨?_,ports,ports,l.space.update (offUpdate a),l.space.update (offUpdate a),heads.scan a⟩,
    next,tables,rest.off a a,rootSelect live tables next.desc d one one left left rfl rfl enough⟩
  rw [headField f]; exact l.ready.row.step

def Bucket (x : Paid) (h : Height) (a : MachineState) : Prop :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {s n}, Held a a s s → frame x s →
    RootBucket x h A c L s s n → n+1 < 2^21 → Drawn c 1 n →
    minimal x h a s c (rank A c L s 1 + 18)

theorem handoff {a : MachineState} (bucket : Bucket x h a) (eq : h = height x.p)
    (held : Held a a s s) (fr : frame x s) (d : Drawn c 1 n)
    (l : RootInput x h A s n) (ok : Sound A c L s s) (ctx : Context h x.p s s)
    (heads : HeadRoom s) (dir : Directory A c s s) (rest : Resting h A c s s 1)
    (more : Stores.OwnerOffer.count s ≠ 0) :
    minimal x h a s c (rank A c L s 1 + 33) := by
  obtain ⟨u,bill,stable,sp,update,next⟩ := rootEnter eq d l ok ctx heads dir rest more
  obtain ⟨fu,num,pads⟩ := stableFrame fr stable sp
  have tail := bucket (held.quiet stable.quiet stable.quiet) fu next l.ready.row.small d
  unfold minimal at tail ⊢
  apply Turn.prepend tail bill num pads
  · exact (Reserve.heapSame update h c).le
  · rw [ordinary,ordinary,Reserve.heapSame update,Reserve.rankSame update,num]
    omega

#print axioms rootEnter
#print axioms handoff
end Physical
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
