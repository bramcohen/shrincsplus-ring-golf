import SignLogA5MatchFresh2752
import SignLogCapPairRun2752
import SignLogHeapRuleMatchRun2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Cache (Slot)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (endAt limitAt)
open Signer.OwnerTip (w read small)
open Alias29.U2752.LogHeap.Logical (Stored)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

structure WriteAt (h : Height) (A c : ℕ → ℕ) (j : ℕ) (s u : MachineState)
    (a : BitVec 256) (m : ℕ) (p : Option ℕ) : Prop where
  layout : Layout h A c s
  lo : 1 < j
  hi : j < h.count
  ptr : s.getReg .x4 = framePtr j
  room : endAt s j < limitAt s j
  out : Stored s u a (c j) m p

theorem WriteAt.keepOf (d : WriteAt h A c j s u a m p) (z : Word)
    (reg : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) (ne : z ≠ framePtr j)
    (gap : z.toNat < A j+32*c j ∨ A j+32*c j+32 ≤ z.toNat)
    (away : ∀ i, p = some i → z.toNat ≠ A j+32*i+24) : u.getMem z = s.getMem z := by
  have := d.lo; have := d.hi
  refine d.out.keepAway z reg (by rwa [d.ptr]) ?_ ?_
  · rwa [slot_eq d.ptr,← (d.layout.inv.cells j (by omega) (by omega)).count,
      d.layout.start j (by omega) (by omega)]
  · intro i e eq
    have lt := d.out.twinLt i e
    obtain ⟨_,_,_,bound⟩ := d.layout.span (j := j) (by omega) (by omega) lt
    apply away i e
    rw [eq,d.layout.oldAddr d.ptr (by omega) (by omega) lt.le]
    change (w (A j+32*i)+w 24).toNat = _
    unfold w; rw [BitVec.ofNat_add]; exact small (by omega)

theorem WriteAt.outHeap (d : WriteAt h A c j s u a m p) (z : Word)
    (reg : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) (ne : z ≠ framePtr j)
    (out : z.toNat < 0x104000 ∨ 0x800000 ≤ z.toNat) : u.getMem z = s.getMem z := by
  have := d.lo; have := d.hi
  obtain ⟨_,_,min,max⟩ := d.layout.free d.ptr (by omega) (by omega) d.room
  refine d.keepOf z reg ne (by omega) fun i e => ?_
  obtain ⟨_,low,_,bound⟩ := d.layout.span (j := j) (by omega) (by omega) (d.out.twinLt i e)
  omega

theorem WriteAt.keep (d : WriteAt h A c j s u a m p)
    (z : Word) (region : (0x80000 ≤ z.toNat ∧ z.toNat < 0x100000) ∨ 0x104000 ≤ z.toNat)
    (gap : z.toNat < A j+32*c j ∨ A j+32*c j+32 ≤ z.toNat)
    (away : ∀ i, p = some i → z.toNat ≠ A j+32*i+24) : u.getMem z = s.getMem z := by
  have := Stores.Owner.Heap.width h; have := d.lo; have := d.hi
  have frame := Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  exact d.keepOf z (by omega) (by intro e; rw [e] at region; omega) gap away

theorem WriteAt.cache (d : WriteAt h A c j s u a m p) (L : Finset (Slot h)) :
    Cache.Keep L s u := by
  have := d.lo
  have := d.hi
  have low := (d.layout.inv.cells j (by omega) (by omega)).low
  rw [d.layout.start j (by omega) (by omega)] at low
  apply Cache.Keep.region
  intro z lo hi
  exact d.keep z (.inl ⟨lo,hi⟩) (by omega) (by intros; omega)

theorem WriteAt.apart (d : WriteAt h A c j s u a m p) (space : Spacing h s) :
    Apart A c h s u j := by
  intro k low high ne i lt r hr
  have := d.lo
  have := d.hi
  obtain ⟨_,min,lim,max⟩ := d.layout.span low high lt
  have f := d.layout.inv.cells j (by omega) (by omega)
  have upto := f.room d.room
  have cnt := f.count
  rw [d.layout.start j (by omega) (by omega)] at cnt
  have far : A k+32*i+8*r < A j ∨ limitAt s j ≤ A k+32*i+8*r := by
    rcases lt_or_gt_of_ne ne with l|g
    · have := d.layout.ordered space low l (by omega)
      omega
    · have := d.layout.ordered space (by omega) g high
      omega
  have pos : (w (A k+32*i+8*r)).toNat = A k+32*i+8*r := small (by omega)
  refine d.keep _ (by omega) (by omega) ?_
  intro x found
  have := d.out.twinLt x found
  omega

theorem WriteAt.prior (d : WriteAt h A c j s u a m p) (lt : i < c j) :
    Append.Prior s u (A j+32*i) (p.map (fun x => A j+32*x)) := by
  have := d.lo
  have := d.hi
  obtain ⟨al,min,_,max⟩ := d.layout.span (j := j) (by omega) (by omega) lt
  let b := A j+32*i
  have older (z : Word) (l : b ≤ z.toNat) (r : z.toNat < b+24) :
      u.getMem z = s.getMem z := by
    unfold b at l r
    exact d.keep z (by omega) (by omega) (by intros; omega)
  have last : u.getMem (w b+24) =
      if p.map (fun x => A j+32*x) = some b then TopTwins.flag (s.getMem (w b+24))
      else s.getMem (w b+24) := by
    split
    next e =>
      have hit : p = some i := by
        cases p with
        | none => simp at e
        | some k =>
          change some (A j+32*k) = some (A j+32*i) at e
          have := Option.some.inj e
          rw [show k = i by omega]
      have changedWord := d.out.twin i hit
      rw [d.layout.oldAddr d.ptr (by omega) (by omega) lt.le] at changedWord
      exact changedWord
    next miss =>
      have pos : (w b+24).toNat = A j+32*i+24 := by
        change (w (A j+32*i)+w 24).toNat = _
        unfold w
        rw [BitVec.ofNat_add]
        exact small (by omega)
      refine d.keep _ (by omega) (by omega) ?_
      intro k e eq
      apply miss
      rw [e,show k = i by omega]
      rfl
  obtain ⟨l,r⟩ := halves s al max 24 (.inr rfl)
  obtain ⟨l',r'⟩ := halves u al max 24 (.inr rfl)
  refine ⟨older _ (by rw [small (by omega)]; exact le_rfl)
    (by rw [small (by omega)]; unfold b; omega),?_,?_,?_,?_⟩
  · apply older <;> rw [small (by omega)] <;> unfold b <;> omega
  · unfold read
    rw [l,l']
    change (extractWord32 (u.getMem (w b+24)) 0).toNat = _
    rw [last]
    split
    · exact congrArg BitVec.toNat (TopTwins.flag_halves _).1
    · rfl
  · unfold read
    rw [r,r']
    change (extractWord32 (u.getMem (w b+24)) 1).toNat = _
    rw [last]
    split
    · rw [(TopTwins.flag_halves _).2]
      rfl
    · rfl
  · intro e he
    rw [getWord32_eq,getWord32_eq,older] <;> rw [alignToDword_toNat,small (by omega)] <;>
      unfold b <;> omega
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump)
open Signer.OwnerTip (w)
open Alias29.U2752.LogHeap.Logical (TwinSpec)
open HT3.Matched (old)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

theorem WriteAt.frame (d : WriteAt h A c j s u a m p) (z : Word)
    (lo : 0x2060 ≤ z.toNat) (hi : z.toNat < 0x104000) (ne : z ≠ framePtr j) :
    u.getMem z = s.getMem z :=
  d.outHeap z (.inr lo) ne (.inl hi)

theorem WriteAt.update (d : WriteAt h A c j s u a m p) : Update s u j 1 := by
  have := d.hi
  have := Stores.Owner.Heap.width h
  have next := d.out.x4.trans d.ptr
  refine ⟨by omega,?_,?_,fun z lo hi ne _ => d.frame z (by omega) (by omega) ne⟩
  · have start := d.out.startEq
    rw [TopHash.start,TopHash.start,next,d.ptr] at start
    exact start
  · rw [← slot_eq next,← slot_eq d.ptr,d.out.endEq]

theorem Cell.prior {b : ℕ} (row : Cell A c L s t j b)
    (l : Append.Prior s u b p) (r : Append.Prior t v b p) :
    Cell A (bump c j 1) L u v j b := by
  refine ⟨r.low.trans (row.low.trans l.low.symm),r.high.trans (row.high.trans l.high.symm),
    r.label.trans (row.label.trans l.label.symm),?_,?_⟩
  · rw [r.flag,l.flag,row.flag]
  · intro e lt
    obtain ⟨x,target,one,two⟩ := row.links e lt
    exact ⟨x,target.move (by intro i; unfold bump; split <;> omega) (fun _ hx => hx),
      (l.links e lt).trans one,(r.links e lt).trans two⟩

theorem WriteAt.words (d : WriteAt h A c j s u a m p) (lt : i < c j) :
    PathWire.words u (w (A j+32*i)) = PathWire.words s (w (A j+32*i)) := by
  have prior := d.prior lt
  have add : w (A j+32*i)+8 = w (A j+32*i+8) := by
    change w (A j+32*i)+w 8 = _
    unfold w
    rw [BitVec.ofNat_add]
  rw [PathWire.words,PathWire.words,add,prior.low,prior.high]

theorem Sound.stored (ok : Sound A c L s t) (op : Operands A c j s t)
    (l : WriteAt h A c j s u a m p) (r : WriteAt h A c j t v a m q)
    (first : TwinSpec s a (c j) p) (second : TwinSpec t a (c j) q)
    (left : Spacing h s) (right : Spacing h t) :
    Sound A (bump c j 1) L u v := by
  have lo : 1 ≤ j := Nat.le_of_lt l.lo
  have hi : j < 2*h.count := by have := l.hi; omega
  have eq := ok.book.twins l.ptr r.ptr lo hi first second
  subst q
  obtain ⟨pos,al,_,bound⟩ := l.layout.free l.ptr lo hi l.room
  have pos' := (r.layout.free r.ptr lo hi r.room).1
  have cache := ok.book.cache.move (l.cache L) (r.cache L)
  refine ⟨ok.book.grow lo hi l.room r.room l.update r.update cache (fun _ hx => hx)
    (l.apart left) (r.apart right) ?_,ok.fit.grow (l.apart left) (fun _ lt => l.words lt) ?_⟩
  · intro i lt
    rcases (show i < c j ∨ i = c j by omega) with old|last
    · exact (ok.book.rows j lo hi i old).prior (l.prior old) (r.prior old)
    · subst i
      exact freshMatch l.out r.out pos pos' al bound op l.hi
  · rw [← pos]
    exact storedFit l.out
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open OwnerMatched (request)
open Issue (Prefix TracePrefix ownerStop)
open Uniform2752.Digest (Place)
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open TopSeek (loc)
open PathWindow (layout_agree stored_agree)
open PathWindow.OwnerPair (pair_call' reply_new scan_new scanned_restore charge_le')
open PathWindow.Matched (restore_agree)

theorem joinAllowed {pos : Place} (tag : (TopHash.header s).toNat % 4096 = 1536)
    (tree : (s.getMem 0x2008).toNat = Packets.pos pos) : permitted (.leaf pos) (request s) := by
  have low : Packets.w0 (request s) % 4096 = 1536 := by
    rw [Packets.w0,request,TopHash.packet,query_word 1 le_rfl _ (by decide),TopHash.pairWords]
    exact tag
  apply Packets.join_permitted pos rfl (by omega) (by omega)
  rw [Packets.w1,request,TopHash.packet,query_word 1 le_rfl _ (by decide),TopHash.pairWords]
  exact tree

theorem joinChecked {pos : Place} (tag : (TopHash.header s).toNat % 4096 = 1536)
    (tree : (s.getMem 0x2008).toNat = Packets.pos pos) : ownerChecked (.leaf pos) (request s) := by
  have low : Packets.w0 (request s) % 4096 = 1536 := by
    rw [Packets.w0,request,TopHash.packet,query_word 1 le_rfl _ (by decide),TopHash.pairWords]
    exact tag
  refine ⟨joinAllowed tag tree,fun _ => ?_⟩
  unfold Packets.w0 at low
  constructor <;> omega

#print axioms joinChecked

theorem ownerSeek (h : Height) : (rootTree h).seek = h.seek := by cases h <;> rfl

theorem matchWalk (oracle : Hash) (pc : s.pc = loc h.seek 90)
    (ready : TopHash.PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat)
    (mode : s.getReg .x7 = 0) :
    ∃ t k tw, Prefix image oracle ownerStop s t k ∧
      TracePrefix oracle ownerStop s t k [request s] ∧ k ≤ 7*n+55 ∧
      t.pc = loc h.seek 18 ∧ Stored s t (oracle (request s)) n m tw ∧
      TwinSpec s (oracle (request s)) n tw := by
  rw [← ownerSeek h] at pc ⊢
  obtain ⟨call,tr⟩ := pair_call' oracle pc ready
  obtain ⟨v,u,_,quiet,upc,f,r,A⟩ := reply_new pc ready table deep (oracle (request s))
  obtain ⟨x,y⟩ := quiet.sound oracle
  obtain ⟨t,k,last,trace,bound,done⟩ := scan_new oracle upc (layout_agree A f.layout)
  obtain ⟨tw,out,first,ins⟩ := OwnerMatched.insert_sharp table f r (scanned_restore A done) low
  have next := ins.pc
  rw [OwnerMatched.destination,mode,if_pos rfl] at next
  refine ⟨t,_,tw,(call.trans x).trans last,(tr.trans y).trans trace,?_,
    (restore_agree v t).pc.trans next,stored_agree out (restore_agree v t),first⟩
  have := charge_le' (u.getReg .x7)
  omega

theorem WriteAt.safe (d : WriteAt h A c j s u a m p) (z : Word)
    (region : z.toNat < 0x1928 ∨ 0x10000 ≤ z.toNat ∧ z.toNat < 0x80000 ∨
      0x100000 ≤ z.toNat ∧ z.toNat < 0x101000 ∨ 0x800000 ≤ z.toNat) :
    u.getMem z = s.getMem z := by
  have := d.lo; have := d.hi; have := Stores.Owner.Heap.width h
  have ptr := Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  exact d.outHeap z (by omega) (by intro e; rw [e] at region; omega) (by omega)

theorem WriteAt.stable (d : WriteAt h A c j s u a m p) : StableWords s u :=
  ⟨fun z hz => d.safe z (by unfold LogCap.OwnerPass.ownerRegion at hz; omega),
    d.safe _ (by decide),d.safe _ (by decide),d.safe _ (by decide)⟩

theorem WriteAt.copy (d : WriteAt h A c j s u a m p) : KeptCopy s u :=
  ⟨d.stable.quiet.low,fun v lo hi => d.safe v (by omega)⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump Drawn)
open HT3.Matched (old)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open Stores.Owner.Heap (Active width)
open TopSeek (word loc)
variable {b : MachineState} {k r : ℕ}

theorem WriteAt.active (d : WriteAt h A c j s u a m p) (before : Active h s c) :
    Active h u (bump c j 1) := by
  have := d.lo
  have := d.hi
  have keep := d.out.regs
  exact ⟨before.toInventory.append d.update (by omega) (by omega) d.room,
    (keep _ (by decide)).trans before.base,(keep _ (by decide)).trans before.root,
    (keep _ (by decide)).trans before.pass,(keep _ (by decide)).trans before.ports.mode,
    (keep _ (by decide)).trans before.ports.src,(keep _ (by decide)).trans before.ports.bytes,
    (keep _ (by decide)).trans before.ports.dst,(keep _ (by decide)).trans before.ports.radix⟩

theorem WriteAt.spacing (d : WriteAt h A c j s u a m p) (before : Spacing h s) :
    Spacing h u := by
  have := width h
  apply before.move
  intro i lo hi
  exact ⟨congrArg BitVec.toNat (d.update.first (show i < 128 by omega)),
    congrArg BitVec.toNat (d.update.field (show i < 128 by omega) 8 (.inl rfl))⟩

theorem WriteAt.packed (d : WriteAt h A c j s u a m p) :
    u.getMem (framePtr j+24) = s.getMem (framePtr j+24) := by
  have := width h
  have := d.hi
  have frame := Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  have val : (24 : Word).toNat = 24 := rfl
  have eq : (framePtr j+24).toNat = 0x101000+64*j+24 := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  exact d.frame _ (by omega) (by omega) (by simp)

theorem drawnBump (lo : 1 < j) (old : Drawn c j n) : Drawn (bump c j 1) j n := by
  constructor
  · rw [bump,if_neg (by unfold Stores.Owner.Lazy.source; omega),old.fromCount]
  · rw [bump,if_neg (by unfold Stores.Owner.Lazy.peer; omega),old.otherCount]

structure Returned (h : Height) (A c : ℕ → ℕ) (s u : MachineState) (j n k : ℕ) : Prop where
  active : Active h u (bump c j 1)
  space : Spacing h u
  pc : u.pc = loc h.seek 18
  ptr : u.getReg .x4 = framePtr j
  row : Stores.Owner.Lazy.Row u j n k
  saved : word u (framePtr j) 28 = Stores.Owner.Lazy.partner u j n k
  update : Update s u j 1
  copy : KeptCopy s u
  tree : u.getMem 0x2008 = s.getMem 0x2008
  link : u.getMem 0x100000 = s.getMem 0x100000
  write : ∃ a m p, WriteAt h A c j s u a m p

theorem WriteAt.returned (d : WriteAt h A c j s u a m p) (before : Active h s c)
    (space : Spacing h s) (pc : u.pc = loc h.seek 18) (draw : Drawn c j n)
    (row : Stores.Owner.Lazy.Row b j n k) (hit : Stores.Owner.Lazy.Hit h (Deep.linked h b) s j n k r) :
    Returned h A c s u j n (k+r+1) := by
  have := width h
  have := d.hi
  have saved := hit.saved (Deep.rowLink h row)
  have active := d.active before
  refine ⟨active,d.spacing space,pc,d.out.x4.trans d.ptr,
    active.row (Nat.le_of_lt d.lo) d.hi ?_ (drawnBump d.lo draw).available hit.bound,
    ?_,d.update,d.copy,d.out.tree,d.safe _ (by decide),⟨_,_,_,d⟩⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,d.packed]
    exact saved.1.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,d.packed,
      Stores.Owner.Lazy.partner,Stores.Owner.Lazy.record,d.update.first (by unfold Stores.Owner.Lazy.peer; omega)]
    exact saved.2
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump endAt limitAt Drawn)
open Alias29.U2752.LogHeap.Logical (TwinSpec)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open Stores.Owner.Heap (Active width)
open TopSeek (word)

open Uniform2752.Digest (Place)
open OwnerMatched (request)

structure MatchedRow (h : Height) (A c : ℕ → ℕ) (b s : MachineState) (j n k r : ℕ) : Prop where
  before : Active h b c
  row : Stores.Owner.Lazy.Row b j n k
  hit : Stores.Owner.Lazy.Hit h (Deep.linked h b) s j n k r
  space : Spacing h s
  layout : Layout h A c s

variable {b d : MachineState} {k r : ℕ}

theorem MatchedRow.active (x : MatchedRow h A c b s j n k r) (hi : j < h.count) :
    Active h s c :=
  Deep.Outcome.active (p := some r) (n := n) (k := k) x.hit x.before x.row.low hi

theorem MatchedRow.run (x : MatchedRow h A c b s j n k r) (oracle : Hash)
    (deep : 4 ≤ j) (hi : j < h.count) (room : endAt s j < limitAt s j)
    (table : HT3.Matched.Table s (c j) m) (draw : Drawn c j n) :
    ∃ u p i, Issue.Prefix image oracle Issue.ownerStop s u i ∧
      Issue.TracePrefix oracle Issue.ownerStop s u i [request s] ∧ i ≤ 7*c j+55 ∧
      WriteAt h A c j s u (oracle (request s)) m p ∧
      TwinSpec s (oracle (request s)) (c j) p ∧ Returned h A c s u j n (k+r+1) := by
  have lo : 1 < j := by omega
  have parent : TopHash.parent s ≠ s.getReg .x6 :=
    fun eq => Nat.not_lt.mpr deep ((x.layout.branch lo hi x.hit.ptr (x.active hi).root).mp eq)
  have low : 0x2060 ≤ (s.getReg .x4).toNat := by
    rw [x.hit.ptr,Stores.Owner.Lazy.frame_nat (by have := width h; omega)]
    omega
  have ready := matchReady x.hit x.row lo x.before.ports
  obtain ⟨u,i,p,path,trace,bound,pc,out,first⟩ :=
    matchWalk oracle x.hit.pc ready table parent low (x.active hi).pass
  have back : WriteAt h A c j s u (oracle (request s)) m p :=
    ⟨x.layout,lo,hi,x.hit.ptr,room,out⟩
  exact ⟨u,p,i,path,trace,bound,back,first,
    back.returned (x.active hi) x.space pc draw x.row x.hit⟩

theorem Sound.matchPair (ok : Sound A c L s t) (oracle : Hash) (pos : Place)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (limit : limitAt t j = limitAt s j)
    (desc : TopSeek.word t (framePtr (j/2)) 12 = TopSeek.word s (framePtr (j/2)) 12)
    (header : t.getMem (framePtr j+32) = s.getMem (framePtr j+32))
    (tag : (s.getMem (framePtr j+32)).toNat % 4096 = 1536)
    (tree : t.getMem 0x2008 = s.getMem 0x2008)
    (place : (s.getMem 0x2008).toNat = Packets.pos pos)
    (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, OwnerWalk oracle pos s t u v (7*c j+55) ∧ Sound A (bump c j 1) L u v ∧
      Returned h A c s u j n (k+r+1) ∧ Returned h A c t v j n (k+r+1) ∧
      (∃ m flag, HT3.Matched.Table s (c j) m ∧
        WriteAt h A c j s u (oracle (OwnerMatched.request s)) m flag) ∧ v.getReg .x26 = u.getReg .x26 := by
  have lo : 1 < j := by omega
  have other : endAt t j < limitAt t j := by
    rw [limit,ok.book.frames.finish (by omega : 1 ≤ j) (by omega)]
    exact room
  have op := ok.book.operands l.hit z.hit lo hi draw
  have eq := op.request ok.book lo hi l.hit.ptr z.hit.ptr header tree
  obtain ⟨m,left,right⟩ := ok.book.tables lo hi l.hit.ptr z.hit.ptr room limit desc
  obtain ⟨u,p,i,path,physicalTrace,bound,one,first,x⟩ := l.run oracle deep hi room left draw
  obtain ⟨v,q,o,path',trace,le,two,second,y⟩ := z.run oracle deep hi other right draw
  rw [eq] at two second
  have twins := ok.book.twins l.hit.ptr z.hit.ptr (by omega) (by omega) first second
  subst q
  have allowed : ownerChecked (.leaf pos) (request t) := by
    rw [eq]
    exact joinChecked (by rw [TopHash.header,l.hit.ptr,tag]) place
  refine ⟨u,v,⟨one.stable,two.stable,⟨i,⟨path,[request s],physicalTrace,by
      intro q hq
      rw [List.mem_singleton] at hq
      rw [hq,← eq]
      exact allowed⟩,bound⟩,o,⟨path',[request t],trace,?_⟩,le⟩,
    ok.stored op one two first second l.space z.space,x,y,⟨m,p,left,one⟩,veto one.out two.out same⟩
  intro query mem
  rw [List.mem_singleton] at mem
  rw [mem]
  exact allowed
end

#print axioms Sound.matchPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
