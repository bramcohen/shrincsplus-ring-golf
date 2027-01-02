import Uniform2752NoncePublicWalk
import SignLogA5RootPair2752

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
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

theorem publicRootPair {D : MenuRelation} [MenuMoves D] (eq : h = height x.p) (d : Drawn c 1 n)
    (l : RootInput x h A s n) (r : RootInput x h A t n)
    (ok : Sound A c L s t) (ctx : ContextFor D h x.p s t) (heads : HeadRoom s)
    (dir : Directory A c s t) (rest : Resting h A c s t 1)
    (twins : t.getReg .x26 = s.getReg .x26) (more : Stores.OwnerOffer.count s ≠ 0) (oracle : Hash := x.h) :
    ∃ u v, PublicWalk x.h oracle x.p s t u v 15 ∧ Update s u 1 0 ∧ OffCursor s u ∧ RootBucketFor D x h A c L u v n := by
  obtain ⟨u,go,f,one,left,ports⟩ := l.prepare eq ok.book.left d
  obtain ⟨v,go',g,two,right,ports'⟩ := r.prepare eq ok.book.right d
  have a : OffCursor s u := fun z _ => congrFun f.mem z
  have b : OffCursor t v := fun z _ => congrFun g.mem z
  have walk : PublicWalk x.h oracle x.p s t u v 15 := by
    apply PublicWalk.ordinary x.h oracle x.p (cursorStable a) (cursorStable b) go go' le_rfl le_rfl
    · rw [f.pc]; cases h <;> decide
    · exact g.pc.trans f.pc.symm
  have next := ctx.off a b
  have tables := dir.off ok.book.left a b
  have live := ok.off a b (ok.book.same f.mem g.mem).frames
  refine ⟨u,v,walk,offUpdate a,a,⟨?_,ports,ports',l.space.update (offUpdate a),r.space.update (offUpdate b),
    heads.scan a⟩,next,tables,rest.off a b,rootSelect live tables next.desc d one two left right ?_ ?_ ?_ ?_⟩
  · rw [headField f]; exact l.ready.row.step
  · rw [headField f]; exact l.ready.row.step
  · rw [headField g,headField f,r.ready.row.index,l.ready.row.index]
  · exact (g.regs _ (by decide)).trans (twins.trans (f.regs _ (by decide)).symm)
  · rw [walk.left.quiet.number]; exact more

#print axioms publicRootPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
