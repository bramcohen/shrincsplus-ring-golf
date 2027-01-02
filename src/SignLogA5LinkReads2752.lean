import SignLogA5DescriptorReach2752
import SignLogCapPairCut2752
import SignLogOwnerRootTag2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (endAt limitAt)
open Cache (Slot)
open Uniform2752.Digest (Place)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (rootTag)
open Uniform2752.JoinLabel (divisor Fits)
open TopHash (modulus residue mid)
open HT3.Matched (Table)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

def childTag (a : BitVec 256) := rootTag (a.extractLsb' 0 64)

theorem childResidue (a : BitVec 256) : a.toNat % 2^120 % 128 = (childTag a).val := by
  unfold childTag rootTag
  change a.toNat % 2^120 % 128 = (a.extractLsb' 0 64).toNat % 128
  rw [BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_zero]
  omega

theorem childIndex (eq : modulus s = divisor 128) (a : BitVec 256) :
    residue (modulus s) (a.extractLsb' 0 64) (mid a) = BitVec.ofNat 64 (childTag a).val := by
  have fit : Fits 128 := by unfold Fits; decide
  apply BitVec.eq_of_toNat_eq
  rw [eq,TopHash.residue_eq fit,childResidue,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((childTag a).isLt.trans (by decide : 128 < 2^64))]

theorem Layout.childTable (f : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (child : j = 2 ∨ j = 3) (room : endAt s j < limitAt s j)
    (root : word s (framePtr 1) 12 = divisor 128) : Table s (c j) 128 := by
  have size : 3 < h.count := by cases h <;> decide
  have lo : 1 < j := by omega
  have hi : j < h.count := by omega
  obtain ⟨_,table⟩ := f.inv.table lo hi ptr room
  refine ⟨table.space,table.before,table.aligned,table.count,by unfold Fits; decide,?_⟩
  rw [modulus,f.parent lo hi ptr,show j/2 = 1 by omega]
  exact root

theorem Descriptors.childTables {L : Finset (Slot h)} (f : Descriptors h p s t)
    (a : Book A c L s t) (left : s.getReg .x4 = framePtr j) (right : t.getReg .x4 = framePtr j)
    (child : j = 2 ∨ j = 3) (room : endAt s j < limitAt s j) :
    Table s (c j) 128 ∧ Table t (c j) 128 := by
  have size : 3 < h.count := by cases h <;> decide
  have lo : 1 ≤ j := by omega
  have hi : j < 2*h.count := by omega
  refine ⟨a.left.childTable left child room f.root,a.right.childTable right child ?_
    ((f.divisors 1 le_rfl (by omega)).trans f.root)⟩
  rw [f.limits j lo hi,a.frames.finish lo hi]
  exact room
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (endAt limitAt)
open Signer.OwnerTip (w small)
open Uniform2752.Digest (Place)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open HT3.Matched (Table)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

open PathWindow.OwnerPair (oldNext atInsert insertAddr)
open TopHash (slot)
open OwnerMatched (request)
open TopSeek (loc)
open Issue (Prefix TracePrefix ownerStop)
open Stores.Owner.LogRows (Tagged)
open Alias29.U2752.LogHeads.Append (pointer)

structure Pending (h : Height) (A c : ℕ → ℕ) (j : ℕ) (s u : MachineState) (a : BitVec 256) : Prop where
  layout : Layout h A c s
  ptr : s.getReg .x4 = framePtr j
  child : j = 2 ∨ j = 3
  room : endAt s j < limitAt s j
  pc : u.pc = h.seek+528
  index : u.getReg .x16 = BitVec.ofNat 64 (childTag a).val
  fresh : HT3.Matched.Fresh s (oldNext (rootTree h) u) a (c j) 128
  receipt : OwnerMatched.Receipt s (oldNext (rootTree h) u) a

theorem childEntry (oracle : Hash) (l : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (child : j = 2 ∨ j = 3) (room : endAt s j < limitAt s j)
    (pc : s.pc = loc h.seek 90) (ready : TopHash.PairReady s) (table : Table s (c j) 128) :
    ∃ u, Prefix image oracle ownerStop s u 42 ∧ TracePrefix oracle ownerStop s u 42 [request s] ∧
      Pending h A c j s u (oracle (request s)) := by
  rw [← ownerSeek h] at pc
  obtain ⟨u,path,trace,next,index,fresh,receipt⟩ := atInsert oracle pc ready table
  rw [insertAddr,ownerSeek] at next
  exact ⟨u,path,trace,l,ptr,child,room,next,index.trans (childIndex table.modEq _),fresh,receipt⟩

theorem Pending.fields (d : Pending h A c j s u a) :
    HT3.Matched.Record s u a 128 ∧ extractWord32 (u.getMem (slot s+24)) 1 = 0 := by
  obtain ⟨v,_,eq,e⟩ := d.fresh.saved
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> rw [← eq]
  · exact e.lo
  · exact e.hi
  · exact e.left
  · exact e.right
  · exact e.label
  · exact e.twin

theorem Pending.position (d : Pending h A c j s u a) :
    slot s = w (A j+32*c j) ∧ (A j+32*c j)%8 = 0 ∧
      0x104000 ≤ A j+32*c j ∧ A j+32*c j+32 ≤ 0x800000 := by
  have size : 3 < h.count := by cases h <;> decide
  have := d.child
  exact d.layout.free d.ptr (by omega) (by omega) d.room

theorem Pending.keep (d : Pending h A c j s u a) (z : Word)
    (out : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
    (gap : z.toNat < A j+32*c j ∨ A j+32*c j+32 ≤ z.toNat) :
    u.getMem z = s.getMem z := by
  obtain ⟨v,parsed,eq,e⟩ := d.fresh.saved
  obtain ⟨pos,_,_,max⟩ := d.position
  exact (e.mem z (by rw [eq,pos,small (by omega)]; exact gap)).trans (parsed.mem z out)

theorem Pending.regs (d : Pending h A c j s u a) (r : Reg)
    (hr : r ∉ TopHash.clobber) : u.getReg r = s.getReg r := by
  obtain ⟨v,parsed,_,e⟩ := d.fresh.saved
  have kept : r ∉ [.x8,.x9,.x16,.x19] := by
    intro bad
    apply hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl <;> decide
  have ne : r ≠ .x16 := by rintro rfl; exact hr (by decide)
  have eq := (e.kept r kept).trans (parsed.regs r hr)
  cases r <;> first | exact eq | exact absurd rfl ne

theorem Pending.tagged (d : Pending h A c j s u a) : Tagged u (slot s) ∧
    pointer u (slot s+28) = 0 ∧ Fit u (slot s) := by
  obtain ⟨pos,al,_,max⟩ := d.position
  obtain ⟨_,_,label,zero⟩ := readFields d.fields.1 d.fields.2 pos al max
  have add (k : ℕ) : w (A j+32*c j)+w k = w (A j+32*c j+k) := by
    unfold w
    rw [BitVec.ofNat_add]
  have add24 : w (A j+32*c j)+24 = w (A j+32*c j+24) := add 24
  have add28 : w (A j+32*c j)+28 = w (A j+32*c j+28) := add 28
  refine ⟨?_,?_,?_⟩
  · rw [Tagged,d.fields.1.lo,pointer,pos,add24]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((childTag a).isLt.trans (by decide : 128 < 2^64))]
    exact label.trans (childResidue a)
  · rw [pointer,pos,add28,zero]
    rfl
  · rw [Fit,d.fields.1.lo,d.fields.1.hi]
    exact (Stores.Cached.value_parent a).trans_lt (Stores.Cached.parent_lt a)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Update bump endAt)
open Cache (Slot)
open Signer.OwnerTip (w small)
open Uniform2752.Digest (Place)
open Stores.Owner.Heap (width)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

open TopHash (slot)
open Stores.Owner.Heap (Active)

variable {L : Finset (Slot h)}

theorem Pending.safe (d : Pending h A c j s u a) (z : Word)
    (region : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat ∧ z.toNat < 0x104000 ∨
      0x800000 ≤ z.toNat) : u.getMem z = s.getMem z := by
  obtain ⟨_,_,low,high⟩ := d.position
  exact d.keep z (by omega) (by omega)

theorem Pending.stable (d : Pending h A c j s u a) : StableWords s u :=
  ⟨fun z hz => d.safe z (by unfold LogCap.OwnerPass.ownerRegion at hz; omega),
    d.safe _ (by decide),d.safe _ (by decide),d.safe _ (by decide)⟩

theorem Pending.copy (d : Pending h A c j s u a) : KeptCopy s u :=
  ⟨d.stable.quiet.low,fun z lo hi => d.safe z (by omega)⟩

theorem Pending.cache (d : Pending h A c j s u a) (L : Finset (Slot h)) :
    Cache.Keep L s u :=
  Cache.Keep.region L (fun z lo hi => d.safe z (by omega))

theorem Pending.transfer (d : Pending h A c j s u a) : Transfer h s u := by
  refine ⟨?_,d.stable.pos,.inl d.receipt.tree⟩
  intro i lo hi z off
  have := width h
  have := spanStatic (i := i) (by omega) z off
  exact d.safe _ (by omega)

theorem Pending.unchanged (d : Pending h A c j s u a) : Update s u 1 0 := by
  refine ⟨by decide,?_,?_,fun x lo hi _ _ => d.safe _ (by omega)⟩
  · rw [TopSeek.first,TopSeek.first,d.safe _ (by decide)]
  · rw [endAt,endAt,word,word,d.safe _ (by decide),Nat.mul_zero,Nat.add_zero]

theorem Pending.after (d : Pending h A c j s u a) : Layout h A c u := by
  have := width h
  have eq : bump c 1 0 = c := by funext k; simp [bump]
  refine ⟨?_,fun k lo hi =>
    (congrArg BitVec.toNat (d.unchanged.first (show k < 128 by omega))).trans
      (d.layout.start k lo hi)⟩
  rw [← eq]
  exact d.layout.inv.move d.unchanged (by simpa using (d.layout.inv.cells 1 le_rfl (by omega)).size)

theorem Pending.active (d : Pending h A c j s u a) (before : Active h s c) : Active h u c :=
  ⟨d.after.inv,(d.regs _ (by decide)).trans before.base,(d.regs _ (by decide)).trans before.root,
    (d.regs _ (by decide)).trans before.pass,(d.regs _ (by decide)).trans before.ports.mode,
    (d.regs _ (by decide)).trans before.ports.src,(d.regs _ (by decide)).trans before.ports.bytes,
    (d.regs _ (by decide)).trans before.ports.dst,(d.regs _ (by decide)).trans before.ports.radix⟩

theorem Pending.append (d : Pending h A c j s u a) (before : Active h s c) :
    AtAppend h c u j (childTag a) := by
  have child := d.child
  have size : 3 < h.count := by cases h <;> decide
  have addr : u.getReg .x8 = slot s := d.fresh.record
  refine ⟨d.pc,(d.regs _ (by decide)).trans d.ptr,(d.active before).root,d.index,?_,?_⟩
  · rw [addr,d.position.1,d.after.address (by omega : 1 ≤ j) (by omega) le_rfl]
  · rw [addr]
    exact d.tagged.2.1

theorem Pending.prior (d : Pending h A c j s u a) (space : Spacing h s)
    (lo : 1 ≤ k) (hi : k < 2*h.count) (lt : i < c k) : Keeps s u (A k+32*i) := by
  have size : 3 < h.count := by cases h <;> decide
  have := d.child
  obtain ⟨_,min,lim,max⟩ := d.layout.span lo hi lt
  have f := d.layout.inv.cells j (by omega) (by omega)
  have room := f.room d.room
  have cnt := f.count
  rw [d.layout.start j (by omega) (by omega)] at cnt
  intro r hr
  have pos : (w (A k+32*i+8*r)).toNat = A k+32*i+8*r := small (by omega)
  refine d.keep _ (by omega) ?_
  rcases lt_trichotomy k j with left|same|right
  · have := d.layout.ordered space lo left (by omega)
    omega
  · subst k
    omega
  · have := d.layout.ordered space (by omega) right hi
    omega

theorem Sound.pending (ok : Sound A c L s t) (l : Pending h A c j s u a)
    (r : Pending h A c j t v a) (left : Spacing h s) (right : Spacing h t) :
    Sound A c L u v := by
  refine ⟨⟨l.after,r.after,ok.book.cache.move (l.cache L) (r.cache L),?_⟩,?_⟩
  · intro k lo hi i lt
    obtain ⟨al,_,_,lim⟩ := l.layout.span lo hi lt
    exact (ok.book.rows k lo hi i lt).move al lim (fun _ => le_rfl) (fun _ hx => hx)
      (l.prior left lo hi lt) (r.prior right lo hi lt)
  · intro k lo hi i lt
    have keep := l.prior left lo hi lt
    have add : w (A k+32*i)+8 = w (A k+32*i+8) := by
      change w (A k+32*i)+w 8 = _
      unfold w
      rw [BitVec.ofNat_add]
    have low : u.getMem (w (A k+32*i)) = s.getMem (w (A k+32*i)) := keep 0 (by decide)
    have high : u.getMem (w (A k+32*i+8)) = s.getMem (w (A k+32*i+8)) := keep 1 (by decide)
    rw [Fit,add,low,high,← add]
    exact ok.fit k lo hi i lt
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (bump endAt limitAt Drawn)
open Cache (Slot)
open Uniform2752.Digest (Place)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open TopHash (residue)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

open OwnerMatched (request)

variable {L : Finset (Slot h)}
variable {b d : MachineState} {r : ℕ}

structure Staged (h : Height) (A c : ℕ → ℕ) (L : Finset (Slot h)) (p : Place)
    (j : ℕ) (s t u v : MachineState) (a : BitVec 256) : Prop where
  left : Pending h A c j s u a
  right : Pending h A c j t v a
  sound : Sound A c L u v
  context : Context h p u v
  cell : Cell A (bump c j 1) L u v j (A j+32*c j)
  first : AtAppend h c u j (childTag a)
  second : AtAppend h c v j (childTag a)
  low : v.getReg .x13 = u.getReg .x13
  high : v.getReg .x15 = u.getReg .x15
  twins : v.getReg .x26 = u.getReg .x26

theorem Context.childPair (ctx : Context h p s t) (ok : Sound A c L s t) (oracle : Hash)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, OwnerWalk oracle p s t u v 42 ∧ Staged h A c L p j s t u v (oracle (request s)) := by
  have size : 3 < h.count := by cases h <;> decide
  have lo : 1 < j := by omega
  have hi : j < h.count := by omega
  have f := ctx.desc
  have other : endAt t j < limitAt t j := by
    rw [f.limits j (by omega) (by omega),ok.book.frames.finish (by omega : 1 ≤ j) (by omega)]
    exact room
  have op := ok.book.operands l.hit z.hit lo hi draw
  have header := f.left.headers j (by omega) hi
  have eq := op.request ok.book lo hi l.hit.ptr z.hit.ptr
    ((f.right.headers j (by omega) hi).trans header.symm)
    (BitVec.eq_of_toNat_eq (f.right.tree.trans f.left.tree.symm))
  obtain ⟨left,right⟩ := f.childTables ok.book l.hit.ptr z.hit.ptr child room
  obtain ⟨u,path,physicalTrace,one⟩ := childEntry oracle l.layout l.hit.ptr child room l.hit.pc
    (matchReady l.hit l.row lo l.before.ports) left
  obtain ⟨v,path',trace,two⟩ := childEntry oracle z.layout z.hit.ptr child other z.hit.pc
    (matchReady z.hit z.row lo z.before.ports) right
  rw [eq] at two
  have allowed : ownerChecked (.leaf p) (request t) := by
    rw [eq]
    refine joinChecked ?_ f.left.tree
    rw [TopHash.header,l.hit.ptr,header]
    exact Stores.Owner.LogRows.JoinHeaders.residue (Stores.Owner.LogRows.JoinHeaders.plan h) hi (by omega)
  have walk : OwnerWalk oracle p s t u v 42 := by
    refine ⟨one.stable,two.stable,⟨42,⟨path,[request s],physicalTrace,by
      intro q hq
      rw [List.mem_singleton] at hq
      rw [hq,← eq]
      exact allowed⟩,le_rfl⟩,42,⟨path',[request t],trace,?_⟩,le_rfl⟩
    intro query mem
    rw [List.mem_singleton] at mem
    rw [mem]
    exact allowed
  obtain ⟨pos,al,_,bound⟩ := one.position
  refine ⟨u,v,walk,one,two,ok.pending one two l.space z.space,
    ⟨ctx.desc.move one.transfer two.transfer,ctx.data.move one.copy two.copy⟩,
    pairedFields one.fields.1 two.fields.1 one.fields.2 two.fields.2 pos two.position.1 al bound op hi,
    one.append (l.active hi),two.append (z.active hi),?_,?_,?_⟩
  · exact two.fresh.low.trans one.fresh.low.symm
  · exact two.fresh.highWord.trans one.fresh.highWord.symm
  · rw [one.regs .x26 (by decide),two.regs .x26 (by decide),same]
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (bump endAt limitAt)
open Signer.OwnerTip (w small)
open Uniform2752.Digest (Place)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (chain_end)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain)
variable {A c : ℕ → ℕ} {q : Word} {a : Fin 128} {xs : List Word} {b : ℕ}

def ClearOf (q : Word) (b : ℕ) := q.toNat < b ∨ b+28 ≤ q.toNat

structure Terminal (h : Height) (A c : ℕ → ℕ) (s : MachineState) (j : ℕ) (q : Word) : Prop where
  layout : Layout h A c s
  space : Spacing h s
  child : j = 2 ∨ j = 3
  room : endAt s j < limitAt s j
  range : InTable s j q
  whereAt : limitAt s j ≤ q.toNat ∧ q.toNat % 4 = 0 ∨
    ∃ i < c j, q.toNat = A j+32*i+28

theorem terminal (l : Layout h A c s) (space : Spacing h s) (child : j = 2 ∨ j = 3)
    (room : endAt s j < limitAt s j) (chain : Chain s (cells (headPtr s j) a) xs q)
    (used : ∀ x ∈ xs, ∃ i < c j, x = Stores.Owner.Lazy.record s j i) :
    Terminal h A c s j q := by
  have size : 3 < h.count := by cases h <;> decide
  have f := l.inv.cells j (by omega) (by omega)
  refine ⟨l,space,child,room,terminalRange f chain used,?_⟩
  rcases chain_end chain with rfl|⟨x,hx,rfl⟩
  · left
    obtain ⟨_,hi,al⟩ := f.head_range
    have pos : (headPtr s j).toNat = limitAt s j := rfl
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨i,lt,rfl⟩ := used x hx
    obtain ⟨_,_,_,max⟩ := l.span (j := j) (by omega) (by omega) lt
    refine .inr ⟨i,lt,?_⟩
    rw [l.address (by omega : 1 ≤ j) (by omega) lt.le]
    change (w (A j+32*i)+w 28).toNat = _
    unfold w
    rw [BitVec.ofNat_add]
    exact small (by omega)

theorem Terminal.align (d : Terminal h A c s j q) : q.toNat % 4 = 0 := by
  have := d.child
  have size : 3 < h.count := by cases h <;> decide
  rcases d.whereAt with hit|⟨i,lt,eq⟩
  · exact hit.2
  · have al := (d.layout.span (j := j) (by omega) (by omega) lt).1
    omega

theorem Terminal.clear (d : Terminal h A c s j q) (lo : 1 ≤ k) (hi : k < 2*h.count)
    (lt : i < bump c j 1 k) : ClearOf q (A k+32*i) := by
  have := d.child
  have size : 3 < h.count := by cases h <;> decide
  have lj : 1 ≤ j := by omega
  have hj : j < 2*h.count := by omega
  have index := d.space.indexed j d.child
  have range := d.range
  unfold InTable at range
  rw [d.layout.start j lj hj] at index range
  unfold ClearOf
  by_cases eq : k = j
  · subst k
    rw [bump,if_pos rfl] at lt
    have f := d.layout.inv.cells j lj hj
    have bound := f.room d.room
    have cnt := f.count
    rw [d.layout.start j lj hj] at cnt
    rcases d.whereAt with hit|⟨m,hm,pos⟩ <;> omega
  rw [bump,if_neg eq] at lt
  have bound := (d.layout.span lo hi lt).2.2.1
  rcases lt_or_gt_of_ne eq with left|right
  · have := d.layout.ordered d.space lo left hj
    omega
  · have sep := d.space.ordered j k lj right hi
    rw [d.layout.start j lj hj,d.layout.start k lo hi] at sep
    omega
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Cache (Slot)
open Signer.OwnerTip (w read small)
open Stores.Owner.LogRows (committed Tagged)
open Alias29.U2752.LogHeads.Append (pointer)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {j b n : ℕ}
  {q : Word} {a : BitVec 32} {L : Finset (Slot h)}

def LinkedAt (s u : MachineState) (q : Word) (a : BitVec 32) :=
  ∀ z : Word, 0x104000 ≤ z.toNat → u.getMem z = (s.setWord32 q a).getMem z

theorem committedLink (save : AtSave h t j n) (hi : j < 128)
    (mem : t.mem = (s.setWord32 q a).mem) : LinkedAt s (committed h t) q a := by
  intro z hz
  have loc := Stores.Owner.Lazy.frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have addr : (alignToDword (t.getReg .x4+4)).toNat < 0x103000 := by
    rw [save.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  change (t.setWord32 (t.getReg .x4+4) ((t.getReg .x8+32).truncate 32)).getMem z = _
  rw [setWord32_eq,MachineState.getMem_setMem_ne (by rintro rfl; omega)]
  exact congrFun mem z

theorem LinkedAt.full (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (gap : ClearOf q b) (i : ℕ) (off : i = 0 ∨ i = 8) :
    u.getMem (w (b+i)) = s.getMem (w (b+i)) := by
  have pos : (w (b+i)).toNat = b+i := small (by omega)
  rw [l _ (by omega),setWord32_eq]
  apply MachineState.getMem_setMem_ne
  intro eq
  rw [eq,alignToDword_toNat] at pos
  unfold ClearOf at gap
  omega

theorem LinkedAt.half (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (i : ℕ) (hi : i < 32) :
    u.getWord32 (w (b+i)) = (s.setWord32 q a).getWord32 (w (b+i)) := by
  rw [getWord32_eq,getWord32_eq,l _ (by rw [alignToDword_toNat,small (by omega)]; omega)]

theorem LinkedAt.before (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (al : b%8 = 0) (aq : q.toNat%4 = 0) (gap : ClearOf q b) (i : ℕ)
    (hi : i < 28) (ai : i%4 = 0) :
    u.getWord32 (w (b+i)) = s.getWord32 (w (b+i)) := by
  rw [l.half min max i (by omega)]
  apply getWord32_setWord32_ne _ _ _ _ aq
  · rw [small (by omega)]
    omega
  · intro eq
    have pos : (w (b+i)).toNat = b+i := small (by omega)
    rw [← eq] at pos
    unfold ClearOf at gap
    omega

theorem LinkedAt.cell (l : LinkedAt s u q a) (r : LinkedAt t v q a)
    (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000) (al : b%8 = 0) (aq : q.toNat%4 = 0)
    (gap : ClearOf q b) (old : Cell A c L s t j b) : Cell A c L u v j b := by
  refine ⟨(r.full min max gap 0 (.inl rfl)).trans (old.low.trans (l.full min max gap 0 (.inl rfl)).symm),
    (r.full min max gap 8 (.inr rfl)).trans (old.high.trans (l.full min max gap 8 (.inr rfl)).symm),
    ?_,?_,?_⟩
  · unfold read
    rw [l.before min max al aq gap 24 (by decide) (by decide),
        r.before min max al aq gap 24 (by decide) (by decide)]
    exact old.label
  · unfold read
    rw [l.half min max 28 (by decide),r.half min max 28 (by decide)]
    by_cases eq : q = w (b+28)
    · rw [eq,getWord32_setWord32_same,getWord32_setWord32_same]
    · have align : (w (b+28)).toNat % 4 = 0 := by rw [small (by omega)]; omega
      rw [getWord32_setWord32_ne _ _ _ _ aq align eq,getWord32_setWord32_ne _ _ _ _ aq align eq]
      exact old.flag
  · intro e he
    obtain ⟨x,target,one,two⟩ := old.links e he
    refine ⟨x,target,?_,?_⟩
    · rw [Nat.add_assoc,l.before min max al aq gap _ (by omega) (by omega)]
      rw [Nat.add_assoc] at one
      exact one
    · rw [Nat.add_assoc,r.before min max al aq gap _ (by omega) (by omega)]
      rw [Nat.add_assoc] at two
      exact two

theorem LinkedAt.payload (l : LinkedAt s u q a)
    (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000) (gap : ClearOf q b) :
    Fit s (w b) → Fit u (w b) := by
  have add : w b+8 = w (b+8) := by change w b+w 8 = _; unfold w; rw [BitVec.ofNat_add]
  unfold Fit
  rw [add,l.full min max gap 8 (.inr rfl)]
  have low : u.getMem (w b) = s.getMem (w b) := l.full min max gap 0 (.inl rfl)
  rw [low]
  exact id

theorem LinkedAt.tagged (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (al : b%8 = 0) (aq : q.toNat%4 = 0) (gap : ClearOf q b) :
    Tagged s (w b) → Tagged u (w b) := by
  have add : w b+24 = w (b+24) := by change w b+w 24 = _; unfold w; rw [BitVec.ofNat_add]
  have low : u.getMem (w b) = s.getMem (w b) := l.full min max gap 0 (.inl rfl)
  unfold Tagged pointer
  rw [add,low,l.before min max al aq gap 24 (by decide) (by decide)]
  exact id
end

#print axioms Context.childPair
#print axioms LinkedAt.tagged
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
