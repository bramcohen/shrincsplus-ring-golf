import SignLogA5RootLane2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Cache (Slot)
open WordMem
open Uniform2752.Digest (Place)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Drawn)
open Signer.OwnerTip (w)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Lazy (source peer drawn)
open Stores.Owner.LogRows (rootTag common_tag scan_at)
open TopSeek (field)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {q : Word}

def supplier (A : ℕ → ℕ) (n : ℕ) := w (A (source 1 n)+32*(n/2))

theorem supplierAt (A : ℕ → ℕ) (d : Drawn c 1 n) : At A c (source 1 n) (supplier A n) :=
  ⟨n/2,by rw [d.fromCount]; omega,rfl⟩

theorem drawnSupplier (l : Layout h A c s) (d : Drawn c 1 n) :
    drawn s 1 n = supplier A n := by
  have size : 3 < h.count := by cases h <;> decide
  exact l.address (j := source 1 n) (i := n/2) (by unfold source; omega)
    (by unfold source; omega) (by rw [d.fromCount]; omega)

theorem rootSelect (ok : Sound A c L s t) (dir : Directory A c s t)
    (desc : Descriptors h p s t) (d : Drawn c 1 n)
    (l : Supply h s (peer 1 n) (supplier A n)) (r : Supply h t (peer 1 n) (supplier A n))
    (one : Reload.Lane h s) (two : Reload.Lane h t)
    (number : (field s 24).toNat = n) (step : field t 24 = field s 24) (twins : t.getReg .x26 = s.getReg .x26)
    (more : Stores.OwnerOffer.count s ≠ 0) :
    ∃ xs q, Reload.BucketState h c s t xs q ∧ Evidence A c L s t xs := by
  have size : 3 < h.count := by cases h <;> decide
  have src : source 1 n = 2 ∨ source 1 n = 3 := by unfold source; omega
  have child : peer 1 n = 2 ∨ peer 1 n = 3 := by unfold peer; omega
  have bound : peer 1 n < 128 := by omega
  have atSrc := supplierAt A d
  have used := atSrc.occupied ok.book.left (by omega) (by omega)
  obtain ⟨items,ends,table,live,keys⟩ := dir _ child
  obtain ⟨x,y⟩ := common_tag ok.book.frames.live used l.tag r.tag l.source r.source
  let tag := rootTag (s.getMem (supplier A n))
  have right := table.right tag
  rw [← desc.head child] at right
  refine ⟨items tag,ends tag,⟨ok.book.frames,one,two,
    scan_at bound l.child l.start x (table.left tag),scan_at bound r.child r.start y right,
    ?_,fun z hz => (live tag z hz).occupied ok.book.left (by omega) (by omega),
    r.source.trans l.source.symm,step,twins,more⟩,ok,?_,fun z hz => (live tag z hz).levelZero child,?_,?_⟩
  · rw [l.source]; exact used
  · rw [l.source]; exact atSrc.levelZero src
  · intro z hz
    have atPeer := live tag z hz
    have bit : s.getReg .x14 = 0 ↔ n%2 = 0 := by
      rw [one.bit,← BitVec.toNat_inj,TopSeek.side,BitVec.toNat_and,number,
        show (1 : Word).toNat = 1 from rfl,Nat.and_one_is_mod] <;> rfl
    rw [l.source,RootOrder]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with even|odd
    · rw [if_pos (bit.mpr even),if_pos (bit.mpr even)]
      rw [source,even] at atSrc
      rw [peer,even] at atPeer
      exact ⟨atSrc,atPeer⟩
    · have ne : s.getReg .x14 ≠ 0 := fun e => by have := bit.mp e; omega
      rw [if_neg ne,if_neg ne]
      rw [source,odd] at atSrc
      rw [peer,odd] at atPeer
      exact ⟨atPeer,atSrc⟩
  · intro z hz
    rw [l.source]
    exact keys tag z hz
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update Drawn)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Lazy (source peer)
open Stores.Owner.LogRows (Tagged)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {q : Word}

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

theorem rootPair (eq : h = height x.p) (d : Drawn c 1 n)
    (l : RootInput x h A s n) (r : RootInput x h A t n)
    (ok : Sound A c L s t) (ctx : Context h x.p s t) (heads : HeadRoom s)
    (dir : Directory A c s t) (rest : Resting h A c s t 1)
    (twins : t.getReg .x26 = s.getReg .x26) (more : Stores.OwnerOffer.count s ≠ 0) :
    ∃ u v, OwnerWalk x.h x.p s t u v 15 ∧ Update s u 1 0 ∧ OffCursor s u ∧ RootBucket x h A c L u v n := by
  obtain ⟨u,go,f,one,left,ports⟩ := l.prepare eq ok.book.left d
  obtain ⟨v,go',g,two,right,ports'⟩ := r.prepare eq ok.book.right d
  have a : OffCursor s u := fun z _ => congrFun f.mem z
  have b : OffCursor t v := fun z _ => congrFun g.mem z
  have walk : OwnerWalk x.h x.p s t u v 15 := by
    apply OwnerWalk.ordinary x.h x.p (cursorStable a) (cursorStable b) go go' le_rfl le_rfl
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump Drawn)
open Signer.OwnerTip (w small)
open Attached.Route (height)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Lazy (source)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {q : Word}

open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {x : Paid} {b d : MachineState} {m : ℕ}

theorem IndexedRow.root (a : IndexedRow h A c b s j m k)
    (src : j = source 1 n) (d : Drawn (bump c j 1) 1 n)
    (step : (word s (framePtr 1) 24).toNat = n) (zero : word s (framePtr 1) 28 = 0)
    (ctrl : Control x s) : RootInput x h A s n := by
  subst j
  have size : 3 < h.count := by cases h <;> decide
  have count := d.fromCount
  rw [bump,if_pos rfl] at count
  have old : c (source 1 n) = n/2 := by omega
  refine ⟨readyAfter a.active le_rfl (by omega) step d a.pc a.ptr,
    ctrl,a.active.base,a.active.ports,a.space,?_,zero⟩
  rw [supplier,← old]
  exact a.tag

theorem IndexedPair.bucket {a b' e w y z : MachineState} {target B : ℕ}
    (pair : IndexedPair h A c L x.p b d s t j m k)
    (f : Front x e w target y z a b') (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b' s t)
    (src : j = source 1 n) (sup : Supplied h (bump c j 1) s t 1 n)
    (rest : Resting h A (bump c j 1) s t 1)
    (origins : Origins x h A (bump c j 1) L s)
    (left : Control x s) (right : Control x t) (more : Stores.OwnerOffer.count s ≠ 0)
    (empty : ∀ {i o}, Held a b' i o → Sound A (bump c j 1) L i o → Context h x.p i o →
      Directory A (bump c j 1) i o → Origins x h A (bump c j 1) L i →
      RootExit x h A (bump c j 1) i o → Update s i 1 0 →
      pairBudgetFor (SuccessAt x a b') x.h x.p i o (B+40*slots i+credit i) (B+40*slots i+credit o)) :
    pairBudgetFor (SuccessAt x a b') x.h x.p s t (B+33+40*slots s+credit s) (B+33+40*slots s+credit t) := by
  have l := pair.left.root src sup.draw sup.step sup.zero left
  have r := pair.right.root src sup.draw sup.other sup.zero' right
  obtain ⟨u,v,walk,enter,off,cut⟩ := rootPair eq sup.draw l r pair.sound pair.context pair.heads
    pair.directory rest pair.twins more
  obtain ⟨xs,q,st,live⟩ := cut.start
  have path := bucketExit f launch init eq room (walk.held held) st live
    (origins.same pair.sound.book.left (unchangedOff off) (copyOff off)) cut.context cut.dir cut.rest
    cut.carry l.ready.row.small sup.draw (by
      intro i o keep ok ctx dir born exit leave
      exact empty keep ok ctx dir born exit (rootTrans enter leave))
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  exact (walk.prepend path).weaken (by omega) (by omega)
end

#print axioms IndexedPair.bucket
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
