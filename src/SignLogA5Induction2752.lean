import SignLogA5ScanCut2752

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
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump)
open Signer.OwnerTip (w)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}
open Stores.Owner.Lazy (source)
open TopSeek (loc)

theorem Returned.control (a : Returned h A c s u j n k) (ctrl : Control x s) : Control x u := by
  obtain ⟨_,_,_,d⟩ := a.write
  exact ⟨(d.out.regs .x3 (by decide)).trans ctrl.ctrl,a.link.trans ctrl.link⟩

theorem Both.fresh (w : Both x A c L s t) (deep : 1 < j)
    (sup : Supplied h c s t j n) (spine : Spine h c s t j) (rest : Resting h A c s t j)
    (pc : s.pc = loc h.seek 18) (pc' : t.pc = loc h.seek 18)
    (ptr : s.getReg .x4 = framePtr (source j n)) (ptr' : t.getReg .x4 = framePtr (source j n)) :
    NewRow x A c L s t j n :=
  ⟨w,deep,sup.hi,sup.room.resolve_left (by omega),sup.draw,sup.zero,sup.zero',
    readyAfter w.left sup.lo sup.hi sup.step sup.draw pc ptr,
    readyAfter w.right sup.lo sup.hi sup.other sup.draw pc' ptr',spine,rest⟩

theorem MatchCut.deepReturn (cut : MatchCut x A c L s t j n k r) (deep : 4 ≤ j)
    (held : Held a b s t) (ih : Smaller x h a b B) (less : rank A c L s j - 40 < B) :
    Within x a b s t (rank A c L s j - 40) := by
  have w := cut.both
  obtain ⟨b₁,b₂,l,z⟩ := cut.rows
  obtain ⟨u,v,walk,ok,left,right,write,twins,desc⟩ :=
    w.ctx.desc.matchPair w.ok x.h l z deep cut.hi cut.draw cut.room w.twins
  have both : Both x A (bump c j 1) L u v := by
    refine ⟨w.origins.deep w.ctx.desc.left l cut.draw write,ok,⟨desc,w.ctx.data.move left.copy right.copy⟩,
      w.dir.deep w.ctx.desc w.space w.other deep left right,headUpdate w.heads left.update,
      left.active,right.active,left.space,right.space,left.control w.ctrl,right.control w.ctrl',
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (bump)
open Signer.OwnerTip (w)
open Attached.Route (height)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Alias29.U2752.LogCap.OwnerPass (slots)
open Reserve (rank)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}
variable {d w y z : MachineState} {target : ℕ}

theorem RootExit.seek (e : RootExit x h A c s t) (ok : Sound A c L s t)
    (ctx : Context h x.p s t) (dir : Directory A c s t)
    (born : Origins x h A c L s) : Seeking x A c L s t 1 := by
  obtain ⟨u,v,l,r⟩ := e.lanes
  have := width h
  exact ⟨⟨born,ok,ctx,dir,e.heads,l.active,r.active,l.space,r.space,l.control,r.control,e.twins,e.more⟩,
    le_rfl,by omega,l.pc,r.pc,l.ptr,r.ptr,.root,e.rest⟩

theorem MatchCut.indexedReturn (cut : MatchCut x A c L s t j n k r)
    (child : j = 2 ∨ j = 3) (f : Front x d w target y z a b)
    (launch : Launch x d w) (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (held : Held a b s t) (ih : Smaller x h a b B) (less : rank A c L s j - 40 < B) :
    Within x a b s t (rank A c L s j - 40) := by
  have old := cut.both
  have floor := Reserve.floor A c L s j
  obtain ⟨b₁,b₂,left,right⟩ := cut.rows
  let R := rank A c L s j - 40 - 2613 + 40*slots s
  have budget : rank A c L s j - 40 + 40*slots s = R+2613 := by unfold R; omega
  unfold Within
  rw [budget]
  apply old.ctx.indexed eq old.ok old.heads old.dir left right child cut.draw cut.room
    old.twins old.ctrl old.ctrl' held (by unfold R; omega)
  intro u v keep one two amount write pair
  obtain ⟨m,src,prev,wait⟩ := cut.spine.pop cut.deep
  have rest := cut.rest.returnTo src pair.left.update pair.right.update (fun _ => pair.rest child cut.draw)
  have sup := wait.supplied src pair.left.update pair.right.update
  rw [show j/2 = 1 by omega] at src rest sup
  have saved := left.hit.saved (Deep.rowLink h left.row)
  have cost := Reserve.chargeIndexed old.ok.book.left pair.sound.book.left child cut.draw
    saved.1 saved.2 pair.left cut.room L
  have room := Reserve.floor A (bump c j 1) L u 1
  have more : Stores.OwnerOffer.count u ≠ 0 := by rw [amount]; exact old.more
  have same : slots u = slots s := congrArg BitVec.toNat amount
  have born := old.origins.indexed old.ctx.desc.left old.ctx.desc.root left cut.draw write
  have path := pair.bucket f launch init eq room keep src sup rest born one two more (by
    intro i o held' ok ctx tables origins exit update
    have rankEq := Reserve.rankSame update A (bump c j 1) L 1
    have smaller : rank A (bump c j 1) L i 1 < B := by omega
    have next := ih smaller held' (.seek (exit.seek ok ctx tables origins))
    rw [rankEq] at next
    exact next)
  exact path.weaken (by unfold R; omega) (by unfold R; omega)

theorem handleMatch (f : Front x d w target y z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (eq : h = height x.p) (ih : Smaller x h a b B) :
    HandleMatch x h a b B := by
  intro A c L s t j n k r held cut less
  by_cases deep : 4 ≤ j
  · exact cut.deepReturn deep held ih less
  have := cut.deep
  exact cut.indexedReturn (by omega) f launch init eq held ih less
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump endAt limitAt)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}

open Stores.Owner.Heap (menu_update baseAt)
open Stores.Owner.Lazy (frame_span frame_ne)
open Attached.Route (OwnerInputs)
open TopSeek (loc)

theorem tipTest (active : Active h s c) (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (room : endAt s j < limitAt s j) :
    ∃ u, Steps image s 6 6 u ∧ u.pc = h.tip ∧ u.getReg .x4 = framePtr j ∧ TopSeek.Kept s u := by
  have size : 3 < h.count := by cases h <;> decide
  have := width h
  have bound : j < 128 := by omega
  have node : Stores.Owner.OpenNode s (framePtr j) 0 :=
    ⟨by rw [BitVec.ult,decide_eq_true_eq]; exact room,
      ((active.cells j (by omega) hi).leaf leaf).1⟩
  obtain ⟨u,run,next,pos,kept⟩ :=
    First.nodeTest (h := h) node pc ptr (frame_span bound) active.root (frame_ne (by omega) bound)
  exact ⟨u,run,next.trans (by cases h <;> rfl),pos,kept⟩

theorem menuParams (start : SearchStart h s t) (keep : OwnerInputs t u) : Stores.Menu.Parameters u :=
  start.ready.parameters.keep (fun z hz => keep z (.inr (.inr (.inr hz)))) (keep _ (by decide))

theorem tipControl {q : Hash} (e : Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (out : Alias29.U2752.Signer.OwnerMenu.Result q s t u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (ctrl : Control x s) : Control x u := by
  have := e.frame_lo
  have := e.apart
  have := e.list_hi
  have := e.owner
  refine ⟨(out.saved _ (by decide)).trans ctrl.ctrl,Eq.trans ?_ ctrl.link⟩
  have addr : (0x100000 : Word).toNat = 0x100000 := rfl
  refine out.frame _ ?_ (by omega) (by omega) ?_
  · unfold Alias29.U2752.Signer.OwnerMenu.Outside Signer.MenuMiss.Safe Signer.MenuMiss.menu
    omega
  · intro i found
    obtain ⟨lo,hi,_⟩ := Alias29.U2752.Signer.OwnerTip.search_found found
    omega

structure TipOut (x : Paid) (h : Height) (c : ℕ → ℕ) (s u : MachineState) (j : ℕ) : Prop where
  active : Active h u (bump c j 1)
  control : Control x u
  pc : u.pc = loc h.seek 18
  ptr : u.getReg .x4 = framePtr j
  update : Update s u j 1
  copy : KeptCopy s u

theorem AtTip.finish (l : AtTip h c s j) (lay : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (ctrl : Control x s)
    (out : Alias29.U2752.Signer.OwnerMenu.Result x.h s t u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) : TipOut x h c s u j := by
  have := width h
  have e := (l.entry lay leaf hi).1
  have up := menu_update (j := j) (by omega) e out
  have v := l.active
  refine ⟨⟨v.toInventory.append up (by omega) hi l.room,out.ports.state,
    (out.saved _ (by decide)).trans v.root,(out.saved _ (by decide)).trans v.pass,
    ⟨out.ports.mode,out.ports.src,out.ports.len,out.ports.dst,out.divisor.trans v.ports.radix⟩⟩,
    tipControl (h := h) (A := A) (c := c) (j := j) e out ctrl,?_,
    (out.saved _ (by decide)).trans l.ptr,up,(tipPreserves e out).2⟩
  rw [out.pc,Alias29.U2752.Signer.OwnerTip.dispatch,v.pass,if_pos rfl]
  cases h <;> rfl
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (bump endAt limitAt)
open Signer.OwnerTip (w)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reserve (rank)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}
variable {d w y z : MachineState} {target : ℕ}

theorem tipReturn (f : Front x d w target y z a b) (held : Held a b s t)
    (old : Both x A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j)
    (spine : Spine h c s t j) (rest : Resting h A c s t 0) :
    ∃ u v len M, OwnerWalk x.h x.p s t u v len ∧ Boundary x h u v M ∧
      M+(6+len) ≤ rank A c L s j := by
  have size : 3 < h.count := by cases h <;> decide
  have la := f.offers.1.move held.left
  have lb := f.offers.2.move held.right
  obtain ⟨u,v,len,K,walk,book,out,_,cost⟩ :=
    old.ok.book.tipRun x.h old.ctx.data la lb leaf hi left right old.twins
  obtain ⟨_,_,one,two,_⟩ := out.calls
  have l := left.finish old.ok.book.left leaf hi old.ctrl one
  have r := right.finish old.ok.book.right leaf hi old.ctrl' two
  have next : Both x A (bump c j 1) K u v := by
    refine ⟨old.origins.tip old.ok.book.left leaf hi left la out,
      ⟨book,old.ok.fit.tip old.ok.book.left leaf hi left one⟩,
      ⟨old.ctx.desc.tip old.ok.book walk leaf hi left right la lb out.toExtended,old.ctx.data.move l.copy r.copy⟩,
      old.dir.tip old.ctx.desc old.ok.book la walk leaf hi left right out.toExtended,
      headUpdate old.heads l.update,l.active,r.active,old.space.update l.update,
      old.other.update r.update,l.control,r.control,out.flag,?_⟩
    rw [walk.left.quiet.number]; exact old.more
  obtain ⟨m,src,prev,wait⟩ := spine.pop (by omega)
  have after := prev.returnTo src l.update r.update
  have idle := (rest.skip j).returnTo src l.update r.update (by intro lt; omega)
  have fresh := next.fresh (by omega : 1 < j/2) (wait.supplied src l.update r.update)
    after idle l.pc r.pc (by rw [l.ptr,← src]) (by rw [r.ptr,← src])
  exact ⟨u,v,len,_,walk,.fresh fresh,
    Reserve.rankTip leaf hi old.left.toInventory left.room wait.left src l.update cost A⟩

theorem Seeking.tip (a' : Seeking x A c L s t j)
    (leaf : h.count ≤ j) (room : endAt s j < limitAt s j)
    (f : Front x d w target y z a b) (held : Held a b s t)
    (ih : Smaller x h a b (rank A c L s j)) : Within x a b s t (rank A c L s j) := by
  have old := a'.both
  have free := old.room a'.lo a'.hi room
  obtain ⟨i,run,pc,ptr,one⟩ := tipTest old.left a'.pc a'.ptr leaf a'.hi room
  obtain ⟨o,run',pc',ptr',two⟩ := tipTest old.right a'.pc' a'.ptr' leaf a'.hi free
  have enter := staticWalk x run run' one two (by rw [pc]; cases h <;> decide) (pc'.trans pc.symm)
  have here := enter.held held
  have now := old.same one two
  have left : AtTip h c i j :=
    ⟨now.left,now.space,menuParams f.pair.first here.left,pc,ptr,by
      simpa only [(sameFrames one two c j).finish,(sameFrames one two c j).limit] using room⟩
  have right : AtTip h c o j :=
    ⟨now.right,now.other,menuParams f.pair.second here.right,pc',ptr',now.room a'.lo a'.hi left.room⟩
  obtain ⟨u,v,len,M,walk,cut,cost⟩ := tipReturn f here now leaf a'.hi left right
    (a'.spine.move (fun i _ _ _ => sameFrames one two c i))
    (a'.rest.move (fun i _ _ _ => sameFrames one two c i))
  rw [Reserve.rankSame (sameUpdate one)] at cost
  have next := ih (by omega : M < rank A c L s j) (walk.held here) cut
  exact (next.prepend (B := M+len) walk le_rfl).prepend enter (by omega)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (endAt limitAt)
open Signer.OwnerTip (w)
open Attached.Route (height)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reserve (rank)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {d w y z : MachineState} {target : ℕ}

theorem Seeking.run (atNode : Seeking x A c L s t j) (f : Front x d w target y z a b)
    (launch : Launch x d w) (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (held : Held a b s t) (ih : Smaller x h a b (rank A c L s j)) :
    Within x a b s t (rank A c L s j) := by
  have lo := atNode.lo
  have size : 3 < h.count := by cases h <;> decide
  by_cases room : j = 1 ∨ endAt s j < limitAt s j
  · by_cases inner : j < h.count
    · cases atNode.rest j lo inner (by omega) with
      | idle l r => exact atNode.descend inner room l r ih held
      | paused deep draw seen l r =>
        exact atNode.paused inner room deep draw seen l r held ih (handleMatch f launch init eq ih)
    · exact atNode.tip (by omega) (by omega) f held ih
  · exact atNode.full eq (by omega) (by omega)

theorem progress (f : Front x d w target y z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (eq : h = height x.p) : Progress x h a b := by
  intro s t B ih held atCut
  cases atCut with
  | seek node => exact node.run f launch init eq held ih
  | fresh row => exact row.run held ih (handleMatch f launch init eq ih)

theorem pairedSeeksHit (f : Front x d w target y z a b) (rows : OrdinaryRows x a) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) :
    pairBudgetFor (SuccessAt x a b) x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) :=
  initialBudget f rows (progress f launch init rfl)

theorem pairedSeeks (f : Front x d w target y z a b) (rows : OrdinaryRows x a) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) :
    pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) := by
  obtain ⟨s,t,i,j,left,right,alt⟩ := pairedSeeksHit f rows launch init
  refine ⟨s,t,i,j,left,right,?_⟩
  rcases alt with ⟨good,other,cost,room⟩ | miss
  · exact .inl ⟨good.1,other,cost,room⟩
  · exact .inr miss
end

#print axioms pairedSeeks
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
