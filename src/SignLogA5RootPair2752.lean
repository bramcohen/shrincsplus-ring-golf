import SignLogA5RootSelect2752

/-! See SignLogA5RootStart2752.md. -/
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

structure RootInput (x : Paid) (h : Height) (A : ℕ → ℕ) (s : MachineState) (n : ℕ) : Prop where
  ready : Deep.Ready h s 1 n
  ctrl : Control x s
  stack : s.getReg .x2 = 0x18d0
  ports : TopHash.Ports s
  space : Spacing h s
  tag : Tagged s (supplier A n)
  zero : word s (framePtr 1) 28 = 0

theorem RootInput.prepare (a : RootInput x h A s n) (eq : h = height x.p)
    (lay : Layout h A c s) (d : Drawn c 1 n) :
    ∃ u, Steps image s 15 15 u ∧ Deep.AtHead h s u n ∧
      Supply h u (peer 1 n) (supplier A n) ∧ Reload.Lane h u ∧ TopHash.Ports u := by
  obtain ⟨u,go,f⟩ := Deep.rootRange a.ready.row a.ready.pc a.ready.child a.ready.link
  have size : 3 < h.count := by cases h <;> decide
  have entry := ((supplierAt A d).occupied lay (by unfold source; omega)
    (by unfold source; omega)).entry lay.inv
  have sup := headSupply f a.ready.row (drawnSupplier lay d) a.tag a.zero
  exact ⟨u,go,f,sup,headLane f a.ready.row eq a.ctrl a.stack sup entry,
    (f.regs _ (by decide)).trans a.ports.mode,(f.regs _ (by decide)).trans a.ports.src,
    (f.regs _ (by decide)).trans a.ports.bytes,(f.regs _ (by decide)).trans a.ports.dst,
    (f.regs _ (by decide)).trans a.ports.radix⟩

structure RootBucket (x : Paid) (h : Height) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (n : ℕ) : Prop where
  carry : RootCarry h s t n
  context : Context h x.p s t
  dir : Directory A c s t
  rest : Resting h A c s t 1
  start : ∃ xs q, Reload.BucketState h c s t xs q ∧ Evidence A c L s t xs

theorem rootPairDry (eq : h = height x.p) (d : Drawn c 1 n)
    (l : RootInput x h A s n) (r : RootInput x h A t n)
    (ok : Sound A c L s t) (ctx : Context h x.p s t) (heads : HeadRoom s)
    (dir : Directory A c s t) (rest : Resting h A c s t 1)
    (twins : t.getReg .x26 = s.getReg .x26) (more : Stores.OwnerOffer.count s ≠ 0) :
    ∃ u v, OwnerWalk x.h x.p s t u v 15 ∧ Dry x.h s u 15 ∧ Update s u 1 0 ∧ OffCursor s u ∧ RootBucket x h A c L u v n := by
  obtain ⟨u,go,f,one,left,ports⟩ := l.prepare eq ok.book.left d
  obtain ⟨v,go',g,two,right,ports'⟩ := r.prepare eq ok.book.right d
  have a : OffCursor s u := fun z _ => congrFun f.mem z
  have b : OffCursor t v := fun z _ => congrFun g.mem z
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by rw [f.pc]; cases h <;> decide
  have dry := drySteps (Issue.OwnerExit.stopped x.h go outside) go
  have walk : OwnerWalk x.h x.p s t u v 15 := by
    apply OwnerWalk.ordinary x.h x.p (cursorStable a) (cursorStable b) go go' le_rfl le_rfl outside
    exact g.pc.trans f.pc.symm
  have next := ctx.off a b
  have tables := dir.off ok.book.left a b
  have live := ok.off a b (ok.book.same f.mem g.mem).frames
  refine ⟨u,v,walk,dry,offUpdate a,a,⟨?_,ports,ports',l.space.update (offUpdate a),r.space.update (offUpdate b),
    heads.scan a⟩,next,tables,rest.off a b,rootSelect live tables next.desc d one two left right ?_ ?_ ?_ ?_⟩
  · rw [headField f]; exact l.ready.row.step
  · rw [headField f]; exact l.ready.row.step
  · rw [headField g,headField f,r.ready.row.index,l.ready.row.index]
  · exact (g.regs _ (by decide)).trans (twins.trans (f.regs _ (by decide)).symm)
  · rw [walk.left.quiet.number]; exact more

theorem rootPair (eq : h = height x.p) (d : Drawn c 1 n)
    (l : RootInput x h A s n) (r : RootInput x h A t n)
    (ok : Sound A c L s t) (ctx : Context h x.p s t) (heads : HeadRoom s)
    (dir : Directory A c s t) (rest : Resting h A c s t 1)
    (twins : t.getReg .x26 = s.getReg .x26) (more : Stores.OwnerOffer.count s ≠ 0) :
    ∃ u v, OwnerWalk x.h x.p s t u v 15 ∧ Update s u 1 0 ∧ OffCursor s u ∧ RootBucket x h A c L u v n := by
  obtain ⟨u,v,walk,_,rest⟩ := rootPairDry eq d l r ok ctx heads dir rest twins more
  exact ⟨u,v,walk,rest⟩

#print axioms RootInput.prepare
#print axioms rootPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
