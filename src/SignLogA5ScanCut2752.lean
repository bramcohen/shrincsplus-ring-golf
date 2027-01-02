import SignLogA5ReserveScan2752
import SignLogRetainedBucket2752
import SignLogA5FirstSteps2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump endAt limitAt Drawn)
open Cache (Slot)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}
open Stores.Owner.Lazy (source count)
open Stores.Owner.Heap (Waiting)
variable {A : ℕ → ℕ} {L : Finset (Slot h)} {r B : ℕ}

theorem chargeMatch (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n k) (cur : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n k)
    (room : endAt s j < limitAt s j) (move : Update s u j 1) (L : Finset (Slot h)) :
    rank A (bump c j 1) L u i + price j (c j) ≤ rank A c L s j + 108 := by
  have paid := fundsDebit l.inv lo.le (by omega) room move
  have keep := savedChange move lo.le hi A
  rw [sameOwed l next lo hi draw a ptr b cur] at keep
  have := descentBound i
  unfold rank
  omega

theorem chargeDeep (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (b : Returned h A c s u j n k) (room : endAt s j < limitAt s j)
    (wait : Waiting s c i m) (src : j = source i m) (L : Finset (Slot h)) :
    rank A (bump c j 1) L u i + suffix m 0 + (7*c j+55) ≤ rank A c L s j - 40 := by
  have cost := chargeMatch (i := i) l next (by omega) hi draw a ptr b.row b.saved room b.update L
  rw [price,if_neg (by omega)] at cost
  have := supplyCost wait src
  omega

theorem chargeIndexed (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (out : IndexedRow h A c s u j n k) (room : endAt s j < limitAt s j)
    (L : Finset (Slot h)) :
    rank A (bump c j 1) L u 1 + 33 ≤ rank A c L s j - 40 - 2613 := by
  have size : 3 < h.count := by cases h <;> decide
  have cost := chargeMatch (i := 1) l next (by omega) (by omega) draw a ptr out.row out.saved room out.update L
  rw [price,if_pos (by omega)] at cost
  omega

end Reserve
end
section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Cache (Slot)
open WordMem
open Uniform2752.Digest (Place)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (endAt limitAt Drawn)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

structure Both (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) : Prop where
  origins : Origins x h A c L s
  ok : Sound A c L s t
  ctx : Context h x.p s t
  dir : Directory A c s t
  heads : HeadRoom s
  left : Active h s c
  right : Active h t c
  space : Spacing h s
  other : Spacing h t
  ctrl : Control x s
  ctrl' : Control x t
  twins : t.getReg .x26 = s.getReg .x26
  more : Stores.OwnerOffer.count s ≠ 0

structure Seeking (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j : ℕ) : Prop where
  both : Both x A c L s t
  lo : 1 ≤ j
  hi : j < 2*h.count
  pc : s.pc = h.seek
  pc' : t.pc = h.seek
  ptr : s.getReg .x4 = framePtr j
  ptr' : t.getReg .x4 = framePtr j
  spine : Spine h c s t j
  rest : Resting h A c s t 0

structure NewRow (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j n : ℕ) : Prop where
  both : Both x A c L s t
  deep : 1 < j
  hi : j < h.count
  room : endAt s j < limitAt s j
  draw : Drawn c j n
  zero : word s (framePtr j) 28 = 0
  zero' : word t (framePtr j) 28 = 0
  left : Deep.Ready h s j n
  right : Deep.Ready h t j n
  spine : Spine h c s t j
  rest : Resting h A c s t j

inductive Boundary (x : Paid) (h : Height) (s t : MachineState) : ℕ → Prop where
  | seek {A c : ℕ → ℕ} {L : Finset (Slot h)} {j : ℕ} (atNode : Seeking x A c L s t j) :
      Boundary x h s t (rank A c L s j)
  | fresh {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n : ℕ} (row : NewRow x A c L s t j n) :
      Boundary x h s t (rank A c L s j + suffix n 0)

def Within (x : Paid) (a b s t : MachineState) (B : ℕ) :=
  pairBudgetFor (SuccessAt x a b) x.h x.p s t (B+40*slots s+credit s) (B+40*slots s+credit t)

def Smaller (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {s t M}, M < B → Held a b s t → Boundary x h s t M → Within x a b s t M

theorem Within.mono (cost : Within x a b s t M) (le : M ≤ B) : Within x a b s t B := by
  unfold Within at *
  exact cost.weaken (by omega) (by omega)

theorem Within.prepend (tail : Within x a b u v M) (walk : OwnerWalk x.h x.p s t u v n)
    (price : M+n ≤ B) : Within x a b s t B := by
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  unfold Within at *
  exact (walk.prepend tail).weaken (by omega) (by omega)

theorem Smaller.walk (ih : Smaller x h a b B) (held : Held a b s t)
    (go : OwnerWalk x.h x.p s t u v n) (next : Boundary x h u v M)
    (cost : M+n ≤ B) (pos : 0 < n) : Within x a b s t B :=
  (ih (by omega : M < B) (go.held held) next).prepend go cost
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt)
open Signer.OwnerTip (w)
open Attached.Route (height)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {d w y z : MachineState} {target : ℕ}

theorem startControl (start : SearchStart (height x.p) s t) : Control x t := by
  refine ⟨start.ready.seek.ctrl,start.ready.link.trans ?_⟩
  rw [← x.rootTree_eq]
  generalize height x.p = h
  cases h <;> rfl

theorem startBoth (f : Front x d w target y z a b) (rows : OrdinaryRows x a) :
    Both x (beginAt a) (fun _ => 0) (∅ : Finset (Slot (height x.p))) a b := by
  obtain ⟨l,r⟩ := f.vacant
  have cache := Cache.empty f.pair.first.ready.clear f.pair.second.ready.clear
  refine ⟨Origins.empty f rows,⟨empty f.initial.frames cache,valuesEmpty _ _ _⟩,
    ⟨descriptors f,f.menuData f.held f.pair.labels⟩,initialDirectory f.initial _,l.heads,
    l.root.ready.active,r.root.ready.active,l.spacing,r.spacing,
    startControl f.pair.first,startControl f.pair.second,
    f.pair.second.ready.seek.twin.trans f.pair.first.ready.seek.twin.symm,?_⟩
  rw [f.fresh.1.1]
  decide

theorem startSeek (f : Front x d w target y z a b) (rows : OrdinaryRows x a) :
    Seeking x (beginAt a) (fun _ => 0) (∅ : Finset (Slot (height x.p))) a b 1 := by
  obtain ⟨l,r⟩ := f.vacant
  have := width (height x.p)
  exact ⟨startBoth f rows,le_rfl,by omega,l.root.pc,r.root.pc,l.root.ptr,r.root.ptr,
    .root,initialResting l r _⟩

def Progress (x : Paid) (h : Height) (a b : MachineState) :=
  ∀ {s t B}, Smaller x h a b B → Held a b s t → Boundary x h s t B → Within x a b s t B

theorem Progress.run (p : Progress x h a b) (B : ℕ) :
    ∀ {s t}, Held a b s t → Boundary x h s t B → Within x a b s t B := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro s t held state
    exact p (by intro i j M lt keep next; exact ih M lt keep next) held state

theorem initialBudget (f : Front x d w target y z a b) (rows : OrdinaryRows x a)
    (p : Progress x (height x.p) a b) :
    pairBudgetFor (SuccessAt x a b) x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) := by
  have path := p.run _ f.held (.seek (startSeek f rows))
  have limit := Reserve.initialRank f.pair.first f.vacant.1 (beginAt a)
  unfold Within at path
  rw [f.fresh.1.amount.1,f.fresh.1.amount.2.2,f.fresh.2.amount.2.2] at path
  have large : 666311421 ≤ CYCLE_LIMIT - 33688580 := by decide
  exact path.weaken (by omega) (by omega)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (endAt limitAt)
open Attached.Route (height)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Reserve (rank)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

open TopSeek (Kept field seekCost root full)
open Stores.Owner.Lazy (frame_span frame_ne)

theorem staticWalk (x : Paid) (l : Steps image s n n u) (r : Steps image t n n v)
    (one : TopSeek.Kept s u) (two : TopSeek.Kept t v)
    (outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (eq : v.pc = u.pc) :
    OwnerWalk x.h x.p s t u v n :=
  OwnerWalk.ordinary x.h x.p (cursorStable (fun z _ => congrFun one.mem z))
    (cursorStable (fun z _ => congrFun two.mem z)) l r le_rfl le_rfl outside eq

theorem keptControl (a : Control x s) (l : TopSeek.Kept s u) : Control x u :=
  ⟨(l.regs _ (by decide)).trans a.ctrl,(congrFun l.mem _).trans a.link⟩

theorem fullMiss (eq : h = height x.p) (active : Active h s c) (ctrl : Control x s)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j) (lo : 1 < j)
    (hi : j < 2*h.count) (done : limitAt s j ≤ endAt s j) :
    ∃ u, Steps image s 5 5 u ∧ TopSeek.Kept s u ∧ MissSite x.caller u := by
  have := width h
  have bound : j < 128 := by omega
  obtain ⟨t,go,here,_,keep⟩ := First.seekRun (h := h) pc (by rw [ptr]; exact frame_span bound)
  have nonroot : root s = false := by
    rw [root,ptr,active.root]
    exact beq_eq_false_iff_ne.mpr (frame_ne lo bound)
  have test : full s = true := by
    unfold limitAt endAt at done
    simp [full,field,ptr,BitVec.ult,Nat.not_lt.mpr done]
  simp only [seekCost,OwnerSeek.seekPC,nonroot,test,Bool.false_eq_true,if_false,if_true] at go here
  have step := Stores.Owner.LogRows.full_exit (h := h) (s := t) here
  have after := keptControl ctrl keep
  exact ⟨t.setPC h.miss,go.trans step,⟨keep.regs,keep.mem⟩,by
    change h.miss = x.caller.pc 55
    rw [eq]; exact x.missPC,after.ctrl,after.link,(keep.regs _ (by decide)).trans active.base⟩

theorem Seeking.full (node : Seeking x A c L s t j) (eq : h = height x.p)
    (lo : 1 < j) (done : limitAt s j ≤ endAt s j) : Within x a b s t (rank A c L s j) := by
  have b := node.both
  have other : limitAt t j ≤ endAt t j := by
    rw [b.ctx.desc.limits j node.lo node.hi,b.ok.book.frames.finish node.lo node.hi]
    exact done
  obtain ⟨u,l,f,one⟩ := fullMiss eq b.left b.ctrl node.pc node.ptr lo node.hi done
  obtain ⟨v,r,g,two⟩ := fullMiss eq b.right b.ctrl' node.pc' node.ptr' lo node.hi other
  have walk := staticWalk x l r f g
    (by rw [one.pc]; generalize x.caller = tree; cases tree <;> decide) (two.pc.trans one.pc.symm)
  have := Reserve.floor A c L s j
  refine Within.prepend (M := 7) ?_ walk (by omega)
  exact heapMiss x.h x.p one two (by omega) (by omega)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Update endAt limitAt)
open Signer.OwnerTip (w)
open Stores.Owner.LogRows (OffCursor)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reserve (rank)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source openAt)

theorem sameFrames (f : TopSeek.Kept s u) (g : TopSeek.Kept t v) (c : ℕ → ℕ) (i : ℕ) :
    Across c c s t u v i := by
  refine ⟨congrFun f.mem _,congrFun g.mem _,?_,?_,rfl,rfl⟩ <;>
    simp only [endAt,limitAt,word,MachineState.getMem,f.mem]

theorem sameUpdate (f : TopSeek.Kept s u) : Update s u 1 0 :=
  offUpdate (fun z _ => congrFun f.mem z)

theorem Both.same (w : Both x A c L s t) (f : TopSeek.Kept s u) (g : TopSeek.Kept t v) :
    Both x A c L u v := by
  have l : OffCursor s u := fun z _ => congrFun f.mem z
  have r : OffCursor t v := fun z _ => congrFun g.mem z
  refine ⟨w.origins.same w.ok.book.left (unchangedOff l) (copyOff l),w.ok.off l r (w.ok.book.same f.mem g.mem).frames,w.ctx.off l r,
    w.dir.off w.ok.book.left l r,w.heads.scan l,w.left.kept f,w.right.kept g,
    w.space.update (sameUpdate f),w.other.update (sameUpdate g),
    keptControl w.ctrl f,keptControl w.ctrl' g,?_,?_⟩
  · exact (g.regs _ (by decide)).trans (w.twins.trans (f.regs _ (by decide)).symm)
  · rw [(cursorStable l).quiet.number]; exact w.more

theorem Both.room (w : Both x A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) : endAt t j < limitAt t j := by
  rw [w.ctx.desc.limits j lo hi,w.ok.book.frames.finish lo hi]
  exact room

theorem Both.openAt (w : Both x A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j) : openAt s j ∧ openAt t j := by
  rcases room with top|free
  · exact ⟨.inl top,.inl top⟩
  exact ⟨.inr (by rw [BitVec.ult,decide_eq_true_eq]; exact free),
    .inr (by rw [BitVec.ult,decide_eq_true_eq]; exact w.room lo hi free)⟩

theorem Seeking.descend (atNode : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j)
    (l : Waiting s c j n) (r : Waiting t c j n)
    (ih : Smaller x h a b (rank A c L s j)) (held : Held a b s t) :
    Within x a b s t (rank A c L s j) := by
  have lo := atNode.lo
  have w := atNode.both
  obtain ⟨one,two⟩ := w.openAt lo atNode.hi room
  obtain ⟨u,go,pc,ptr,f⟩ := First.descendRun (w.left.node lo hi l.step) atNode.pc atNode.ptr one l.cursor
  obtain ⟨v,go',pc',ptr',g⟩ := First.descendRun (w.right.node lo hi r.step) atNode.pc' atNode.ptr' two r.cursor
  have walk := staticWalk x go go' (f) (g) (by rw [pc]; cases h <;> decide) (pc'.trans pc.symm)
  have spine := atNode.spine.push (n := n) ⟨lo,hi,room,l,r⟩
  have next : Seeking x A c L u v (source j n) :=
    ⟨w.same f g,by unfold source; omega,by unfold source; omega,pc,pc',ptr,ptr',
      spine.move (fun i _ _ _ => sameFrames f g c i),
      atNode.rest.move (fun i _ _ _ => sameFrames f g c i)⟩
  exact ih.walk held walk (.seek next) (Reserve.rankDescend (sameUpdate f) lo hi A c L n) (by omega)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Update endAt limitAt Drawn)
open Signer.OwnerTip (w)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}

theorem scanCopy (f : Deep.Outcome h s u j n k result) (bound : j < 128) : KeptCopy s u :=
  ⟨(f.stable bound).quiet.low,fun z _ hi => f.change.outside bound z (by omega)⟩

theorem scanControl (a : Control x s) (f : Deep.Outcome h s u j n k result) (bound : j < 128) :
    Control x u :=
  ⟨(f.change.regs .x3 (by decide)).trans a.ctrl,
    (f.change.outside bound _ (by decide)).trans a.link⟩

theorem Both.scan (w : Both x A c L s t) (lo : 1 < j) (hi : j < h.count)
    (f : Deep.Outcome h s u j n k result) (g : Deep.Outcome h t v j n k result) :
    Both x A c L u v := by
  have := width h
  have bound : j < 128 := by omega
  have a := scanUpdate bound f.change
  have b := scanUpdate bound g.change
  refine ⟨w.origins.same w.ok.book.left (fun z hz => f.change.outside bound z (by omega)) (scanCopy f bound),
    ⟨w.ok.book.scan lo.le hi f g,
    w.ok.fit.transport w.ok.book.left (fun z hz => f.change.outside bound z (by omega))⟩,
    ⟨w.ctx.desc.move (Transfer.scan bound f.change) (Transfer.scan bound g.change),
      w.ctx.data.move (scanCopy f bound) (scanCopy g bound)⟩,
    w.dir.scan w.ok.book.left bound f.change g.change,headUpdate w.heads a,
    f.active w.left lo.le hi,g.active w.right lo.le hi,w.space.update a,w.other.update b,
    scanControl w.ctrl f bound,scanControl w.ctrl' g bound,?_,?_⟩
  · have left : u.getReg .x26 = s.getReg .x26 := f.change.regs .x26 (by decide)
    have right : v.getReg .x26 = t.getReg .x26 := g.change.regs .x26 (by decide)
    exact right.trans (w.twins.trans left.symm)
  · rw [(f.stable bound).quiet.number]; exact w.more

theorem scanRoom (a : Update s u j 0) (room : endAt s j < limitAt s j) :
    endAt u j < limitAt u j := by
  have eq : limitAt u j = limitAt s j := congrArg BitVec.toNat (a.field a.bound 8 (.inl rfl))
  simpa [eq,a.finish] using room

structure MatchCut (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j n k r : ℕ) : Prop where
  both : Both x A c L s t
  deep : 1 < j
  hi : j < h.count
  room : endAt s j < limitAt s j
  draw : Drawn c j n
  spine : Spine h c s t j
  rest : Resting h A c s t j
  rows : ∃ b d, MatchedRow h A c b s j n k r ∧ MatchedRow h A c d t j n k r

structure Scanning (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j n k B : ℕ) : Prop where
  both : Both x A c L s t
  deep : 1 < j
  hi : j < h.count
  room : endAt s j < limitAt s j
  draw : Drawn c j n
  spine : Spine h c s t j
  rest : Resting h A c s t j
  left : Stores.Owner.Lazy.Row s j n k
  right : Stores.Owner.Lazy.Row t j n k
  balance : Reserve.ScanBalance A c L s j n k B
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (endAt limitAt Drawn)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}

def HandleMatch (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {u v j n k r},
    Held a b u v → MatchCut x A c L u v j n k r →
    rank A c L u j - 40 < B → Within x a b u v (rank A c L u j - 40)

theorem Scanning.run (cut : Scanning x A c L s t j n k B)
    (held : Held a b s t) (ih : Smaller x h a b B) (matchStep : HandleMatch x h a b B)
    (walk : OwnerWalk x.h x.p s t u v (M+Deep.price n k result)) (cost : M ≤ 28)
    (l : Deep.Outcome h s u j n k result) (r : Deep.Outcome h t v j n k result) :
    Within x a b s t B := by
  have lo := cut.deep
  have hi := cut.hi
  have := width h
  have bound : j < 128 := by omega
  have left := scanUpdate bound l.change
  have right := scanUpdate bound r.change
  have next := cut.both.scan lo hi l r
  have path := cut.spine.cursor left right
  cases result with
  | none =>
    change Stores.Owner.Lazy.Advanced h (Deep.linked h s) u j n k at l
    change Stores.Owner.Lazy.Advanced h (Deep.linked h t) v j n k at r
    have ready : Seeking x A c L u v j :=
      ⟨next,lo.le,by omega,l.pc,r.pc,l.ptr,r.ptr,path,
        cut.rest.exhausted cut.draw cut.left cut.right l r⟩
    have charge := cut.balance.empty lo hi left l.cursor
    exact ih.walk held walk (.seek ready) (by omega) (by rw [Deep.price]; omega)
  | some i =>
    change Stores.Owner.Lazy.Hit h (Deep.linked h s) u j n k i at l
    change Stores.Owner.Lazy.Hit h (Deep.linked h t) v j n k i at r
    have saved := l.saved (Deep.rowLink h cut.left)
    have charge := cut.balance.hit lo hi left next.ok.book.left cut.draw saved.1 saved.2
    have hit : MatchCut x A c L u v j n k i :=
      ⟨next,lo,hi,scanRoom left cut.room,cut.draw,path,cut.rest.cursor left right,s,t,
        ⟨cut.both.left,cut.left,l,next.space,next.ok.book.left⟩,
        ⟨cut.both.right,cut.right,r,next.other,next.ok.book.right⟩⟩
    have less : rank A c L u j - 40 < B := by omega
    exact (matchStep (walk.held held) hit less).prepend walk (by omega)

theorem NewRow.run (a' : NewRow x A c L s t j n) (held : Held a b s t)
    (ih : Smaller x h a b (rank A c L s j + suffix n 0))
    (hit : HandleMatch x h a b (rank A c L s j + suffix n 0)) :
    Within x a b s t (rank A c L s j + suffix n 0) := by
  obtain ⟨u,v,res,go,_,_,l,r⟩ := a'.both.ok.book.fresh x.h x.p a'.deep a'.hi a'.draw a'.left a'.right
  have cut : Scanning x A c L s t j n 0 (rank A c L s j + suffix n 0) :=
    ⟨a'.both,a'.deep,a'.hi,a'.room,a'.draw,a'.spine,a'.rest,a'.left.row,a'.right.row,
      Reserve.freshBalance A c L n a'.zero⟩
  exact cut.run held ih hit go (by decide) l r

theorem Seeking.paused (a' : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j) (deep : 1 < j) (draw : Drawn c j n)
    (seen : k ≤ Stores.Owner.Lazy.count n) (l : Paused A s j n k) (r : Paused A t j n k)
    (held : Held a b s t) (ih : Smaller x h a b (rank A c L s j))
    (hit : HandleMatch x h a b (rank A c L s j)) : Within x a b s t (rank A c L s j) := by
  have f := a'.both
  obtain ⟨one,two⟩ := f.openAt a'.lo a'.hi room
  obtain ⟨row,ptr⟩ := l.restore f.ok.book.left f.left a'.lo hi draw seen
  obtain ⟨row',ptr'⟩ := r.restore f.ok.book.right f.right a'.lo hi draw seen
  obtain ⟨u,v,res,go,_,_,first,last⟩ := f.ok.book.suspended x.h x.p deep hi draw
    ⟨row,a'.pc,a'.ptr,one,ptr⟩ ⟨row',a'.pc',a'.ptr',two,ptr'⟩
  have cut : Scanning x A c L s t j n k (rank A c L s j) :=
    ⟨f,deep,hi,room.resolve_left (by omega),draw,a'.spine,a'.rest.skip j,row,row',
      Reserve.pausedBalance f.ok.book.left deep hi draw seen l L⟩
  exact cut.run held ih hit go (by unfold Stores.Owner.Lazy.tests; split <;> omega) first last
end
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
