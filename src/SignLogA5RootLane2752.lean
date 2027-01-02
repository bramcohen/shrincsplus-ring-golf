import SignLogA5SpineMove2752
import SignLogA5FirstOwner2752
import SignLogRetainedOffer2752
import SignLogRetainedBucket2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open WordMem
open Uniform2752.Digest (Place)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Update endAt)
open Cache (Slot)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

open Stores.Owner.Heap.Seek (HeapKept)

theorem heapFrame (a : HeapKept s u) : Update s u 1 0 := by
  refine ⟨by decide,a.first (by decide),?_,fun z lo _ _ _ => a z lo⟩
  rw [endAt,endAt,word,word,a _ (by decide),Nat.mul_zero,Nat.add_zero]

theorem Resting.reach (a : Resting h A c l r 1) (path : Reach x h c q l r ys s t xs) :
    Resting h A c s t 1 := by
  induction path with
  | start => exact a
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    exact (ih.off f g).cursor (heapFrame (callbackHeap left)) (heapFrame (callbackHeap right))

theorem Resting.empty {i j : MachineState} (a : Resting h A c s t 1)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : Resting h A c i j 1 :=
  let ⟨⟨f,g⟩,fi,gj⟩ := emptyOff st scan moved
  (a.off f g).off fi gj

theorem initialResting (a : Vacant h s) (b : Vacant h t) (A : ℕ → ℕ) :
    Resting h A (fun _ => 0) s t 0 :=
  fun _ lo hi _ => .idle (a.waiting _ lo hi) (b.waiting _ lo hi)

theorem rootTrans (a : Update s t 1 0) (b : Update t u 1 0) : Update s u 1 0 :=
  ⟨by decide,b.start.trans a.start,by rw [b.finish,a.finish,Nat.mul_zero,Nat.add_zero],
    fun z lo hi ne diff => (b.keep z lo hi ne diff).trans (a.keep z lo hi ne diff)⟩

theorem rootPath (path : Reach x h c q l r ys s t xs) : Update l s 1 0 := by
  induction path with
  | start => exact offUpdate (fun _ _ => rfl)
  | next before st scan left right gl gr ih =>
    have off := (scan.out.off st.left.caller.scan.root).1
    exact rootTrans (rootTrans ih (offUpdate off)) (heapFrame (callbackHeap left))

theorem rootEnd {i j : MachineState} (path : Reach x h c q l r ys s t [])
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : Update l i 1 0 :=
  let ⟨⟨f,_⟩,fi,_⟩ := emptyOff st scan moved
  rootTrans (rootTrans (rootPath path) (offUpdate f)) (offUpdate fi)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Cache (Slot)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

open Stores.OwnerOffer (Snapshot)
open Stores.OwnerOffer.Callback (Resume)
open Stores.Owner.LogRows (scanning)
open TopSeek (field)

theorem reloadPorts (ports : TopHash.Ports s)
    (run : LogHeads.Scan.Result (scanning h s) u) (done : answered x h u v)
    (go : Resume (rootTree h) (atOffer h u) v) : TopHash.Ports (reload h v) := by
  unfold answered at done
  exact ⟨go.hash,go.src,go.len,go.dst,(congrArg Snapshot.radix done.snapshot).trans
    ((run.regs .x27 (by unfold scratch; decide)).trans ports.radix)⟩

structure RootCarry (h : Height) (s t : MachineState) (n : ℕ) : Prop where
  step : (field s 24).toNat = n
  left : TopHash.Ports s
  right : TopHash.Ports t
  space : Spacing h s
  other : Spacing h t
  heads : HeadRoom s

theorem RootCarry.reach (a : RootCarry h l r n) (path : Reach x h c q l r ys s t xs) :
    RootCarry h s t n := by
  induction path with
  | start => exact a
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have eq := (st.nextWithStep scan left right gl gr).1
    have first := offUpdate f
    have other := offUpdate g
    have lc := heapFrame (callbackHeap left)
    have rc := heapFrame (callbackHeap right)
    exact ⟨(congrArg BitVec.toNat eq).trans ih.step,
      reloadPorts ih.left scan.out.left left gl,reloadPorts ih.right scan.out.right right gr,
      (ih.space.update first).update lc,(ih.other.update other).update rc,
      headUpdate (headUpdate ih.heads first) lc⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Drawn)
open Cache (Slot)
open Signer.OwnerTip (small)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

open TopSeek (field)

open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source peer count)
variable {b d : MachineState}

theorem incrementStep (x : Word) (step : x.toNat = n) (small : n+1 < 2^21) :
    (((x+1).truncate 32).zeroExtend 64).toNat = n+1 := by
  have one : (1 : Word).toNat = 1 := rfl
  have sum : (x+1).toNat = n+1 := by
    rw [BitVec.toNat_add_of_lt (by omega),one,step]
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,sum,Nat.mod_eq_of_lt (by omega)]

theorem rootWait (draw : Drawn c 1 n) (ptr : s.getReg .x4 = 0x101040)
    (step : (field s 24).toNat = n+1) (zero : field s 28 = 0) : Waiting s c 1 (n+1) := by
  have next : source 1 (n+1) = peer 1 n := by unfold source peer; omega
  have other : peer 1 (n+1) = source 1 n := by unfold source peer; omega
  rw [field,ptr] at step zero
  refine ⟨step,zero,?_,?_⟩
  · rw [next,draw.otherCount]; rfl
  · rw [other,draw.fromCount]; unfold count; omega

theorem RootCarry.rest (a : RootCarry h s t n) (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v b d) (rest : Resting h A c s t 1) : Resting h A c b d 0 := by
  obtain ⟨node,node'⟩ := scan.roots st
  have step : (u.getReg .x13).toNat = n :=
    (congrArg BitVec.toNat ((scan.out.left.regs .x13 (by unfold scratch; decide)).trans
      st.left.step)).trans a.step
  have next : (field b 24).toNat = n+1 := by
    rw [(advanced node moved.left).2.1]
    exact incrementStep _ step small
  exact (rest.empty st scan moved).fill (.idle
    (rootWait draw (moved.left.frame.trans node) next moved.zero)
    (rootWait draw (moved.right.frame.trans node') (by rw [moved.same]; exact next) moved.zero'))
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory Drawn)
open Cache (Slot)
open Signer.OwnerTip (small)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

open Stores.Owner.LogRows (scanning)

open TopSeek (Write incWord)
open Stores.Owner.Lazy (count)
variable {b d : MachineState}

structure ExitLane (x : Paid) (h : Height) (c : ℕ → ℕ) (s u : MachineState) : Prop where
  active : Stores.Owner.Heap.Active h u c
  control : Control x u
  pc : u.pc = h.seek
  ptr : u.getReg .x4 = framePtr 1
  twins : u.getReg .x26 = s.getReg .x26
  space : Spacing h u
  heads : HeadRoom s → HeadRoom u

theorem exitLane (eq : h = height x.p) (a : Reload.Lane h s) (ports : TopHash.Ports s)
    (space : Spacing h s) (run : LogHeads.Scan.Result (scanning h s) u)
    (off : OffCursor s u) (wr : Write u b (incWord u))
    (pc : b.pc = h.seek) (inv : Inventory h b c) : ExitLane x h c s b := by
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

structure RootExit (x : Paid) (h : Height) (A c : ℕ → ℕ) (u v : MachineState) : Prop where
  rest : Resting h A c u v 0
  heads : HeadRoom u
  twins : v.getReg .x26 = u.getReg .x26
  more : Stores.OwnerOffer.count u ≠ 0
  lanes : ∃ s t, ExitLane x h c s u ∧ ExitLane x h c t v

theorem RootCarry.exit (a : RootCarry h s t n) (eq : h = height x.p)
    (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v b d) (rest : Resting h A c s t 1) : RootExit x h A c b d := by
  obtain ⟨⟨f,g⟩,fi,_⟩ := emptyOff st scan moved
  have left := exitLane eq st.left a.left a.space scan.out.left f moved.left moved.pc moved.inv.left
  have right := exitLane eq st.right a.right a.other scan.out.right g moved.right moved.pc' moved.inv.right
  refine ⟨a.rest small draw st scan moved rest,left.heads a.heads,
    right.twins.trans (st.twins.trans left.twins.symm),?_,s,t,left,right⟩
  rw [(cursorStable fi).quiet.number,(cursorStable f).quiet.number]
  exact st.more
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Update Drawn)
open Cache (Slot)
open Signer.OwnerTip (w small)
open Attached.Route (height)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open TopSeek (side)

def Hit (x : Paid) (a b i : MachineState) : Prop :=
  ∃ (h : Height) (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState),
    h = height x.p ∧ OwnerView x A c L s ∧ Held a b s t ∧ Roots h c s t ∧
    OfferReads x s ∧ Done x.caller s i (x.h (query s)) ∧ i.getReg .x10 = 1

def SuccessAt (x : Paid) (a b i : MachineState) : Prop :=
  Issue.Opening.Typed i ∧ Hit x a b i

theorem Origins.onHit {a b : MachineState} (origins : Origins x h A c L l)
    (live : Evidence A c L l r ys) (eq : h = height x.p) :
    OnHit (SuccessAt x a b) x h c q a b l r ys := by
  intro s t u v i p xs path now scan keep done hit reads typed
  have pass := now.right.row.paid.trans now.left.row.paid.symm
  have bit := now.right.bit.trans ((congrArg side now.step).trans now.left.bit.symm)
  obtain ⟨_,roots,_,_⟩ := scan.offer now.left.caller now.right.caller now.drawn pass bit
    now.source now.twins
  have tree : rootTree h = x.caller := by rw [eq,x.rootTree_eq]
  unfold answered at done
  rw [tree] at done
  exact ⟨typed,h,A,c,L,_,_,eq,origins.view live path now scan,keep,roots,reads,done,hit⟩


theorem bucketExit {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (origins : Origins x h A c L l) (ctx : Context h x.p l r) (dir : Directory A c l r)
    (rest : Resting h A c l r 1) (carry : RootCarry h l r n)
    (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (empty : ∀ {i j}, Held a b i j → Sound A c L i j → Context h x.p i j →
      Directory A c i j → Origins x h A c L i → RootExit x h A c i j → Update l i 1 0 →
      pairBudgetFor (SuccessAt x a b) x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudgetFor (SuccessAt x a b) x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply bucketDirectory f launch init eq room held st live ctx dir (origins.onHit live eq)
  intro s t u v i j path now scan moved keep sound next tables
  exact empty keep sound next tables
    ((origins.reach live path).advance (live.reach path).book.left now scan moved)
    ((carry.reach path).exit eq small draw now scan moved (rest.reach path)) (rootEnd path now scan moved)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Attached.Route (height)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Lazy (source peer drawn)
open Stores.Owner.LogRows (Tagged)
open TopSeek (field draw other first)
open Alias29.U2752.LogHeads.Append (pointer)
open Alias29.U2752.LogHeads.Scan (saved)
open Reload (RowData supply)
variable {x : Paid} {q : Word}

theorem headField (a : Deep.AtHead h s u n) (off : ℕ) :
    field u off = word s (framePtr 1) off := by
  rw [field,a.ptr,word,word,MachineState.getMem,a.mem]
  rfl

theorem headSupply (a : Deep.AtHead h s u n) (row : Stores.Owner.Lazy.Row s 1 n 0)
    (addr : drawn s 1 n = q) (tag : Tagged s q) (zero : word s (framePtr 1) 28 = 0) :
    Supply h u (peer 1 n) q := by
  refine ⟨a.pc,a.ptr,(a.regs _ (by decide)).trans row.root,a.peerPtr,a.addr.trans addr,?_,?_⟩
  · rw [Tagged,pointer,getWord32_eq,MachineState.getMem,MachineState.getMem,a.mem]
    exact tag
  · have eq : saved u = field u 28 := by
      change (u.getWord32 (u.getReg .x4+28)).zeroExtend 64 = _
      rw [field,TopSeek.word_eq_getWord32 (by rw [a.ptr]; decide)]
      rfl
    exact eq.trans ((headField a 28).trans zero)

theorem headData (a : Deep.AtHead h s u n) (row : Stores.Owner.Lazy.Row s 1 n 0) : RowData u := by
  have dr : draw u = framePtr (source 1 n) := by
    rw [draw,headField a,headField a,row.left,row.index]
    exact row.select.1
  have op : other u = framePtr (peer 1 n) := by
    rw [other,headField a,headField a,row.left,row.index]
    exact row.select.2
  refine ⟨(a.regs _ (by decide)).trans row.pass,dr.symm ▸ row.children.1,
    op.symm ▸ row.children.2,?_,?_⟩
  · rw [dr,Stores.Owner.Lazy.frame_nat (by unfold source; omega)]
    unfold source
    omega
  · rw [a.addr,supply,dr,headField a,row.index,a.shift,TopSeek.first,MachineState.getMem,a.mem]
    rfl

theorem headLane (a : Deep.AtHead h s u n) (row : Stores.Owner.Lazy.Row s 1 n 0)
    (eq : h = height x.p) (ctrl : Control x s) (stack : s.getReg .x2 = 0x18d0)
    (sup : Supply h u (peer 1 n) q) (entry : Stores.OwnerOffer.Entry q) : Reload.Lane h u := by
  refine ⟨⟨sup.ready (by unfold peer; omega) entry,sup.parent,
    (a.regs _ (by decide)).trans ctrl.ctrl,?_,(a.regs _ (by decide)).trans stack⟩,
    headData a row,?_,?_⟩
  · rw [eq,x.rootTree_eq]
    exact (congrFun a.mem _).trans ctrl.link
  · rw [headField a,row.index,a.step]
  · rw [headField a,row.index,row.bit,a.bit]
end

#print axioms headLane
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
