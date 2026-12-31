import SignLogHeapSeekRegs2752
import SignLogSeekRowRun2752
import SignLogHeapRuleMatch2752
import SignLogHeapRank2752
import SignLogHeapTraverse2752
import SignLogHeapShape2752

/-!
Phase rule 4 of the paid traversal, below the root: one row (cost plan H4, logical side).

* `Heap.restate H st cu`: the active frame with STEP and CUR replaced. `Heap.advanced` (STEP + 1,
  CUR 0) is a row with no equal label; `Heap.cursored cu` (CUR saved) is a hit.
  `Realizes.restate`: `Realizes` survives any step that writes only the active frame's STEP/CUR
  doubleword and keeps the registers of `Keeps`.
* `RowAt l I H s c`: seek word 24 of a join below the root with the join registers, the drawn record
  `STEP/2` of the supplier present, and the partner slots `[c, rowEnd)` present, where
  `rowEnd = STEP/2 + STEP mod 2`. `RowAt.input` reads the machine preconditions `RowIn` of
  `SignLogSeekRowRun2752` from it.
* `RowAt.run`: either `AtSeek l I H.advanced` after exactly `4(rowEnd − c) + 18` steps, or
  `MatchAt` at `H.cursored` (CUR past the first equal partner `c + i`) with the two operands
  ordered by the side bit (`hitLeft`, `hitRight`), after `4i + 22` steps.
* `Traverse.row_step`: the `row` rule of `SignLogHeapTraverse2752.Rules` for `2 ≤ H.active`. A
  row is booked as `rowBook n`: one scan (40 fixed steps) and `4n` loop steps, with `n` the slots
  read. Rank: an advance lowers `remaining` (`remaining_advanced`); a hit keeps it and lowers the
  phase weight.

What the row reads (the drawn record, the partner count, the STEP bound and the saved CUR slot
`c ≤ rowEnd`) comes from `Shape l H none`, carried by `Real` (`Shape.row_facts`, `Shape.cursor`).
The successor shapes are `Shape.advance` and `Shape.hit` with the entry `a = H.active`.

Hypotheses of `row_step`, both named and both ledger-only:
* `advInv`, `hitInv`: the invariant `Inv` after an advance or a hit, with the booked ledger.

They are jointly satisfiable, by `Inv` always true. The root row (active frame 1, through the
indexed helper scan) is not covered here.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span loc stateAddr incWord current clipped slot)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState} {j k c : ℕ}

theorem HeadFrame.row (hj : j < count l)
    (keep : ∀ q, q ≠ addr j + 24 → t.getMem q = s.getMem q) : HeadFrame s t := by
  intro q lo _ _
  apply keep
  rintro rfl
  have := LowerFrames.count_le l
  rw [frame_off hj (by decide),show (24 : Word).toNat = 24 from rfl] at lo
  omega

theorem Traverse.SearchKeep.row (hj : j < count l)
    (keep : ∀ q, q ≠ addr j + 24 → t.getMem q = s.getMem q) : Traverse.SearchKeep s t := by
  have := LowerFrames.count_le l
  have off := frame_off hj (off := 24) (by decide)
  rw [show (24 : Word).toNat = 24 from rfl] at off
  exact ⟨HeadFrame.row hj keep,Traverse.searchMemory_one (by omega) (by omega) keep⟩

#print axioms Traverse.SearchKeep.row
#print axioms HeadFrame.row

/-- The active frame with STEP and CUR replaced. -/
def Heap.restate (H : Heap) (st : ℕ) (cu : BitVec 32) : Heap :=
  { H with frame := Function.update H.frame H.active ⟨H.top.recs,st,cu⟩ }

/-- After a row with no equal label: STEP advanced, CUR cleared. -/
def Heap.advanced (H : Heap) : Heap := H.restate (H.top.step + 1) 0

/-- After a hit: CUR saved. -/
def Heap.cursored (H : Heap) (cu : BitVec 32) : Heap := H.restate H.top.step cu

theorem restate_frame (H : Heap) (st : ℕ) (cu : BitVec 32) (j : ℕ) :
    (H.restate st cu).frame j = if j = H.active then ⟨H.top.recs,st,cu⟩ else H.frame j := by
  simp only [Heap.restate,Function.update_apply]

theorem restate_recs (H : Heap) (st : ℕ) (cu : BitVec 32) (j : ℕ) :
    ((H.restate st cu).frame j).recs = (H.frame j).recs := by
  rw [restate_frame]
  split_ifs with e
  · rw [e]; rfl
  · rfl

theorem restate_active (H : Heap) (st : ℕ) (cu : BitVec 32) :
    (H.restate st cu).active = H.active := rfl

theorem restate_top (H : Heap) (st : ℕ) (cu : BitVec 32) :
    (H.restate st cu).top = ⟨H.top.recs,st,cu⟩ := by
  change (H.restate st cu).frame H.active = _
  rw [restate_frame,if_pos rfl]

theorem get_congr {xs ys : List Rec} (e : xs = ys) (k : ℕ) (h1 : k < xs.length)
    (h2 : k < ys.length) : xs.get ⟨k,h1⟩ = ys.get ⟨k,h2⟩ := by
  subst e; rfl

/-- `Realizes` survives a write of the active frame's STEP/CUR doubleword. -/
theorem Realizes.restate (r : Realizes l I H s) (hA : 1 ≤ H.active ∧ H.active < count l)
    (keep : ∀ x, x ≠ addr H.active + 24 → t.getMem x = s.getMem x)
    (regs : Keeps s t) {st : ℕ} {cu : BitVec 32}
    (w0 : extractWord32 (t.getMem (addr H.active + 24)) 0 = BitVec.ofNat 32 st)
    (w1 : extractWord32 (t.getMem (addr H.active + 24)) 1 = cu) :
    Realizes l I (H.restate st cu) t := by
  have cl := LowerFrames.count_le l
  have sA : (addr H.active + 24 : Word).toNat = 0x92000 + 64 * H.active + 24 :=
    (frame_off (l := l) (off := 24) hA.2 (by decide)).trans rfl
  have fk (j : ℕ) (hj : j < count l) (off : Word) (ho : off.toNat < 64)
      (ne : j ≠ H.active ∨ off.toNat ≠ 24) :
      t.getMem (addr j + off) = s.getMem (addr j + off) := by
    apply keep
    intro e
    have := congrArg BitVec.toNat e
    rw [frame_off hj ho,sA] at this
    rcases ne with h|h <;> omega
  have hk (q : Word) (hq : 0xb1000 ≤ q.toNat) : t.getMem q = s.getMem q := by
    apply keep; intro e; have := congrArg BitVec.toNat e; rw [sA] at this; omega
  have lk (q : Word) (hq : q.toNat < 0x92000) : t.getMem q = s.getMem q := by
    apply keep; intro e; have := congrArg BitVec.toNat e; rw [sA] at this; omega
  have wk (j : ℕ) (hj : j < count l) (off d : Word) (e : alignToDword off = d) (hd : d.toNat < 64)
      (ne : j ≠ H.active ∨ d.toNat ≠ 24) :
      t.getWord32 (addr j + off) = s.getWord32 (addr j + off) :=
    w32_keep (addr_span (l := l) hj).1 off (by rw [e]; exact fk j hj d hd ne)
  refine ⟨fun j h1 hj => ?_,fun j h1 hj => ?_,fun j h1 hj => ?_,fun j h1 hj => ?_,
    fun j h2 hj => ?_,?_,fun j h2 hj k hk' => ?_,fun j hj2 a ha => ?_,
    fun f hf k hk' => ?_,?_,?_⟩
  · have st0 := r.static j h1 hj
    have nd (d : ℕ) (h : d ≠ 24) : j ≠ H.active ∨ d ≠ 24 := .inr h
    refine ⟨?_,?_,?_,?_,?_,?_,fun tip => ?_,?_,?_,?_⟩
    · exact (wk j hj 0 0 (by decide) (by decide) (nd _ (by decide))).trans st0.start
    · exact (wk j hj 8 8 (by decide) (by decide) (nd _ (by decide))).trans st0.limit
    · exact (wk j hj 12 8 (by decide) (by decide) (nd _ (by decide))).trans st0.modulus
    · exact (wk j hj 16 16 (by decide) (by decide) (nd _ (by decide))).trans st0.left
    · exact (wk j hj 20 16 (by decide) (by decide) (nd _ (by decide))).trans st0.parent
    · exact (fk j hj 32 (by decide) (nd _ (by decide))).trans st0.header
    · exact (wk j hj 40 40 (by decide) (by decide) (nd _ (by decide))).trans (st0.triple tip)
    · exact (wk j hj 48 48 (by decide) (by decide) (nd _ (by decide))).trans st0.out
    · exact (wk j hj 52 48 (by decide) (by decide) (nd _ (by decide))).trans st0.used
    · exact (wk j hj 56 56 (by decide) (by decide) (nd _ (by decide))).trans st0.stop
  · rw [restate_recs]
    exact (wk j hj 4 0 (by decide) (by decide) (.inr (by decide))).trans (r.finish j h1 hj)
  · rw [restate_frame]
    split_ifs with e
    · rw [e,w32 (addr_span (l := l) hA.2).1 t 24,show alignToDword (24 : Word) = 24 by decide,
        show byteOffset (24 : Word) / 4 = 0 by decide]
      exact w0
    · exact (wk j hj 24 24 (by decide) (by decide) (.inl e)).trans (r.step j h1 hj)
  · rw [restate_frame]
    split_ifs with e
    · rw [e,w32 (addr_span (l := l) hA.2).1 t 28,show alignToDword (28 : Word) = 24 by decide,
        show byteOffset (28 : Word) / 4 = 1 by decide]
      exact w1
    · exact (wk j hj 28 24 (by decide) (by decide) (.inl e)).trans (r.cur j h1 hj)
  · rw [restate_recs]; exact r.room j h2 hj
  · rw [restate_recs]; exact r.root
  · have e := restate_recs H st cu j
    have hk2 : k < (H.frame j).recs.length := e ▸ hk'
    rw [get_congr e k hk' hk2]
    have rm := r.room j h2 hj
    have hkc : k < capacity l j := by omega
    have lo := lists_ge_frames (l := l) (j := j) (by omega)
    have o (off : Word) (ho : off.toNat < 32) := rec_off (l := l) hj hkc ho
    have z : recAddr l j k + (0 : Word) = recAddr l j k := by simp
    have o0 := o 0 (by decide)
    rw [z] at o0
    refine (r.recs j h2 hj k hk2).transfer (rec_span hj hkc).1 (hk _ (by rw [o0]; omega))
      (hk _ (by rw [o 8 (by decide)]; omega)) (hk _ (by rw [o 16 (by decide)]; omega))
      (hk _ (by rw [o 24 (by decide)]; omega))
  · obtain ⟨d,ch⟩ := r.chains j hj2 a ha
    have tg : tagged l ((H.restate st cu).frame j) j a = tagged l (H.frame j) j a := by
      unfold tagged; rw [restate_recs]
    rw [tg]
    have hjc : j < count l := by have := count_ge l; omega
    have lo := lists_ge_frames (l := l) (j := j) (by omega)
    have hl := limit_nat (l := l) hjc
    have fit := lists_fit (l := l) hjc
    have rm := r.room j (by omega) hjc
    refine ⟨d,Chain.keep_on ch (fun q => 0xb1000 ≤ q.toNat) ?_ ?_ ?_⟩
    · show 0xb1000 ≤ (cell l j a).toNat
      have : (cell l j a).toNat = (lists l j).toNat + 32 * capacity l j + 4 * a := by
        rw [cell,heads,BitVec.toNat_add,hl,w,BitVec.toNat_ofNat]
        omega
      omega
    · intro p mem
      obtain ⟨k,hk2,e⟩ := tagged_mem mem
      have r28 := rec_off (l := l) (k := k) (off := 28) hjc (by omega) (by decide)
      rw [show (28 : Word).toNat = 28 from rfl] at r28
      subst e
      show 0xb1000 ≤ (recAddr l j k + 28).toNat
      omega
    · intro q hq
      have al := alignToDword_toNat q
      exact hk _ (by omega)
  · exact (lk _ (source_lt hf hk')).trans (r.triples f hf k hk')
  · exact (lk 0x2008 (by decide)).trans r.tree
  · have g := r.regs.congr regs
    exact ⟨g.state,g.control,g.mode,g.root,g.batch,g.packet,g.size,g.output,g.veto,g.radix⟩

theorem restate_step_same (H : Heap) (cu : BitVec 32) (j : ℕ) :
    ((H.cursored cu).frame j).step = (H.frame j).step := by
  unfold Heap.cursored
  rw [restate_frame]
  split_ifs with e
  · rw [e]; rfl
  · rfl

theorem remaining_cursored (H : Heap) (cu : BitVec 32) :
    remaining l (H.cursored cu) = remaining l H := by
  unfold remaining halfSteps freeSlots
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by rw [restate_step_same])
  · exact Finset.sum_congr rfl (fun j _ => by unfold Heap.cursored; rw [restate_recs])

theorem remaining_advanced (ha : 1 ≤ H.active) (hc : H.active < count l / 2)
    (bound : H.top.step < 2 * capacity l (2 * H.active) + 1) :
    remaining l H.advanced + 1 = remaining l H := by
  refine remaining_advance ha hc bound (fun j e => ?_) ?_ ?_
  · unfold Heap.advanced; rw [restate_frame,if_neg e]
  · unfold Heap.advanced; rw [restate_recs]
  · unfold Heap.advanced; rw [restate_frame,if_pos rfl]; rfl


/-- The end of the partner range of the active row: `STEP/2 + STEP mod 2`. -/
def Heap.rowEnd (H : Heap) : ℕ := H.top.step / 2 + H.top.step % 2

/-- The left and right operands of a hit at partner index `p`. -/
def Heap.hitLeft (H : Heap) (p : ℕ) : ℕ := if H.top.step % 2 = 1 then p else H.top.step / 2
def Heap.hitRight (H : Heap) (p : ℕ) : ℕ := if H.top.step % 2 = 1 then H.top.step / 2 else p

/-- A row at seek word 24 of a join below the root, scanning the partner slots from `c`. -/
structure RowAt (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) (c : ℕ) : Prop where
  here : Here l I H s
  pc : s.pc = loc (seekPC l) 24
  deep : 2 ≤ H.active
  join : H.active < count l / 2
  room : H.top.recs.length < capacity l H.active
  drawnReg : s.getReg .x9 = addr H.supplier
  partnerReg : s.getReg .x8 = addr H.other
  stepReg : s.getReg .x13 = (BitVec.ofNat 32 H.top.step).zeroExtend 64
  sideReg : s.getReg .x14 = TopSeek.side ((BitVec.ofNat 32 H.top.step).zeroExtend 64)
  cursor : s.getReg .x16 = recAddr l H.other c
  drawn : H.top.step / 2 < (H.frame H.supplier).recs.length
  le : c ≤ H.rowEnd
  partners : H.rowEnd ≤ (H.frame H.other).recs.length
  bound : H.top.step < 2 * capacity l (2 * H.active) + 1

section Row
variable {c : ℕ}

theorem RowAt.sup_lt (a : RowAt l I H s c) : H.supplier < count l := by
  have := a.join; unfold Heap.supplier; omega

theorem RowAt.other_lt (a : RowAt l I H s c) : H.other < count l := by
  have := a.join; unfold Heap.other; omega

theorem RowAt.sup_two (a : RowAt l I H s c) : 2 ≤ H.supplier := by
  have := a.deep; unfold Heap.supplier; omega

theorem RowAt.other_two (a : RowAt l I H s c) : 2 ≤ H.other := by
  have := a.deep; unfold Heap.other; omega

theorem Here.first (a : Here l I H s) (h1 : 1 ≤ j) (hj : j < count l) :
    TopSeek.first s (addr j) = lists l j := by
  have fit := lists_fit (l := l) hj
  rw [TopSeek.first_eq,TopSeek.word_eq_getWord32 (addr_span hj).1]
  have st := (a.real.static j h1 hj).start
  rw [show addr j + BitVec.ofNat 64 0 = addr j + 0 from rfl,st,ze_trunc _ (by omega)]

theorem step_nat (a : RowAt l I H s c) : (s.getReg .x13).toNat = H.top.step := by
  have cap := lists_fit (l := l) (j := 2 * H.active) (by have := a.join; omega)
  have b := a.bound
  rw [a.stepReg]
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem RowAt.disp (a : RowAt l I H s c) :
    (TopSeek.displacement s).toNat = 32 * (H.top.step / 2) := by
  have e := step_nat a
  have cap := lists_fit (l := l) (j := 2 * H.active) (by have := a.join; omega)
  have b := a.bound
  rw [TopSeek.displacement,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,e,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem RowAt.current (a : RowAt l I H s c) :
    current s = recAddr l H.supplier (H.top.step / 2) := by
  have hs := a.sup_lt
  have rm := a.here.real.room _ a.sup_two hs
  have dr := a.drawn
  have fit := lists_fit (l := l) hs
  apply BitVec.eq_of_toNat_eq
  show (TopSeek.first s (s.getReg .x9) + TopSeek.displacement s).toNat = _
  rw [a.drawnReg,a.here.first (by have := a.sup_two; omega) hs,
    BitVec.toNat_add,a.disp,rec_toNat hs (by omega)]
  omega

theorem RowAt.clip (a : RowAt l I H s c) :
    (TopSeek.clipped s).toNat = (lists l H.other).toNat + 32 * H.rowEnd := by
  have ho := a.other_lt
  have rm := a.here.real.room _ a.other_two ho
  have pr := a.partners
  have fit := lists_fit (l := l) ho
  have bt := a.here.batch
  have sd : (s.getReg .x14 <<< (5 : Nat)).toNat = 32 * (H.top.step % 2) := by
    rw [a.sideReg,side_nat,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    have := Nat.mod_lt H.top.step (show 0 < 2 by decide)
    rw [Nat.mod_eq_of_lt (show H.top.step % 2 < 2^64 by omega)]
    omega
  have lim : TopSeek.clipped s = TopSeek.limit s := by
    simp only [TopSeek.clipped,bt,Bool.false_and,Bool.false_eq_true,if_false]
  rw [lim]
  show (TopSeek.first s (s.getReg .x8) + TopSeek.displacement s + (s.getReg .x14 <<< (5 : Nat))).toNat = _
  rw [a.partnerReg,
    a.here.first (by have := a.other_two; omega) ho,BitVec.toNat_add,BitVec.toNat_add,a.disp,sd]
  unfold Heap.rowEnd
  have : H.rowEnd ≤ capacity l H.other := by unfold Heap.rowEnd at pr ⊢; omega
  unfold Heap.rowEnd at this
  omega

theorem RowAt.slotEq (a : RowAt l I H s c) {i : ℕ} (hi : c + i ≤ capacity l H.other) :
    TopSeek.slot s i = recAddr l H.other (c + i) := by
  have ho := a.other_lt
  have fit := lists_fit (l := l) ho
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.slot,a.cursor,BitVec.toNat_add,rec_toNat ho (by omega),rec_toNat ho hi,BitVec.toNat_ofNat]
  omega

theorem RowAt.input (a : RowAt l I H s c) : RowIn l s (H.rowEnd - c) := by
  have hs := a.sup_lt
  have ho := a.other_lt
  have rmS := a.here.real.room _ a.sup_two hs
  have rmO := a.here.real.room _ a.other_two ho
  have pr := a.partners
  have le := a.le
  have dr := a.drawn
  have fit := lists_fit (l := l) ho
  have al := lists_align (l := l) (j := H.other) (by omega)
  refine ⟨a.pc,a.here.real.regs.batch,?_,a.here.span,?_,?_,?_,?_,?_⟩
  · rw [a.here.frame,a.here.real.regs.root]
    intro e
    have := congrArg BitVec.toNat e
    rw [addr_lt a.here.active.2,show (0x92040 : Word).toNat = 0x92040 from rfl] at this
    have := a.deep
    omega
  · rw [a.partnerReg]; exact addr_span ho
  · rw [a.drawnReg]; exact addr_span hs
  · rw [a.current]; exact rec_span hs (by omega)
  · rw [a.cursor]
    refine ⟨?_,?_⟩
    · rw [rec_toNat ho (by omega)]; omega
    · rw [rec_toNat ho (by omega)]; unfold MEMORY_BYTES; omega
  · rw [a.clip,a.cursor,rec_toNat ho (by omega)]
    omega

/-- A row ends at the seek word with STEP advanced, or at the matched word of the first equal
partner `c + i` with CUR saved past it. -/
theorem RowAt.run (a : RowAt l I H s c) :
    ∃ t k, Plain l s t k ∧
      ((AtSeek l I H.advanced t ∧ k = 4 * (H.rowEnd - c) + 18) ∨
       ∃ i < H.rowEnd - c,
         MatchAt l I (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)) t
           (H.hitLeft (c + i)) (H.hitRight (c + i)) ∧ k = 4 * i + 22) := by
  obtain ⟨t,k,pl,_,ro1,ro2,ro3,out⟩ := row_plain a.input
  have hA := a.here.active
  have ho := a.other_lt
  have hs := a.sup_lt
  have rmO := a.here.real.room _ a.other_two ho
  have pr := a.partners
  have le := a.le
  have fitO := lists_fit (l := l) ho
  have sa : stateAddr s = addr H.active + 24 := by rw [stateAddr,a.here.frame]
  have keep (x : Word) (ne : x ≠ addr H.active + 24) : t.getMem x = s.getMem x :=
    ro3 x (by rw [sa]; exact ne)
  have kp : Keeps s t := keeps_of ro1 (by decide)
  have x4 : t.getReg .x4 = addr H.active := ro2.trans a.here.frame
  have old0 : extractWord32 (s.getMem (addr H.active + 24)) 0 = BitVec.ofNat 32 H.top.step := by
    have old : s.getWord32 (addr H.active + 24) = BitVec.ofNat 32 H.top.step :=
      a.here.real.step _ hA.1 hA.2
    rw [← old,w32 (addr_span (l := l) hA.2).1 s 24,show alignToDword (24 : Word) = 24 by decide,
      show byteOffset (24 : Word) / 4 = 0 by decide]
  refine ⟨t,k,pl,?_⟩
  rcases out with ⟨_,tpc,st,hk⟩ | ⟨i,hi,_,_,tpc,st,x17,x18,hk⟩
  · left
    rw [sa] at st
    have w0 : extractWord32 (t.getMem (addr H.active + 24)) 0 = BitVec.ofNat 32 (H.top.step + 1) := by
      rw [st,incWord,(WordMem.extractWord32_replaceWord32_other _ _).2,
        (WordMem.extractWord32_replaceWord32_same _ _).1]
      apply BitVec.eq_of_toNat_eq
      have e := step_nat a
      have b := a.bound
      have cap := lists_fit (l := l) (j := 2 * H.active) (by have := a.join; omega)
      have one : BitVec.toNat (1 : Word) = 1 := rfl
      simp only [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,e,
        BitVec.toNat_ofNat,one]
      omega
    have w1 : extractWord32 (t.getMem (addr H.active + 24)) 1 = 0 := by
      rw [st,incWord]; exact (WordMem.extractWord32_replaceWord32_same _ _).2
    exact ⟨⟨a.here.real.restate hA keep kp w0 w1,tpc,hA,x4⟩,hk⟩
  · right
    have hci : c + i < H.rowEnd := by omega
    have capO : c + i + 1 ≤ capacity l H.other := by omega
    have sl := a.slotEq (i := i) (by omega)
    have sl1 : TopSeek.slot s i + 32 = recAddr l H.other (c + i + 1) := by
      rw [sl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,rec_toNat ho (by omega),rec_toNat ho capO,
        show (32 : Word).toNat = 32 from rfl]
      omega
    rw [sa] at st
    have w0 : extractWord32 (t.getMem (addr H.active + 24)) 0 = BitVec.ofNat 32 H.top.step := by
      rw [st,(WordMem.extractWord32_replaceWord32_other _ _).2]; exact old0
    have w1 : extractWord32 (t.getMem (addr H.active + 24)) 1 =
        (recAddr l H.other (c + i + 1)).truncate 32 := by
      rw [st,(WordMem.extractWord32_replaceWord32_same _ _).2,sl1]
    have real := a.here.real.restate hA keep kp w0 w1
    have side : s.getReg .x14 = BitVec.ofNat 64 (H.top.step % 2) := by rw [a.sideReg,side_nat]
    have room : (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)).top.recs.length <
        capacity l (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)).active := by
      unfold Heap.cursored; rw [restate_top]; exact a.room
    have dr := a.drawn
    have rl (j : ℕ) : ((H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)).frame j).recs =
        (H.frame j).recs := by unfold Heap.cursored; rw [restate_recs]
    have lcE : (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)).lc = H.lc := rfl
    refine ⟨i,hi,⟨⟨real,hA,x4⟩,tpc,a.deep,a.join,room,?_,?_,?_,?_⟩,hk⟩
    all_goals rw [lcE]
    all_goals (try rw [rl])
    · rcases Nat.mod_two_eq_zero_or_one H.top.step with e | e
      · rw [Heap.hitLeft,if_neg (by omega)]
        have : H.supplier = H.lc := by unfold Heap.supplier Heap.lc; omega
        rw [← this]; exact dr
      · rw [Heap.hitLeft,if_pos e]
        have : H.other = H.lc := by unfold Heap.other Heap.lc; omega
        rw [← this]; omega
    · rcases Nat.mod_two_eq_zero_or_one H.top.step with e | e
      · rw [Heap.hitRight,if_neg (by omega)]
        have : H.other = H.lc + 1 := by unfold Heap.other Heap.lc; omega
        rw [← this]; omega
      · rw [Heap.hitRight,if_pos e]
        have : H.supplier = H.lc + 1 := by unfold Heap.supplier Heap.lc; omega
        rw [← this]; exact dr
    · rcases Nat.mod_two_eq_zero_or_one H.top.step with e | e
      · have bz : (s.getReg .x14 != 0) = false := by rw [side,e]; decide
        rw [x17,bz,Heap.hitLeft,if_neg (show ¬ (H.top.step % 2 = 1) by omega)]
        simp only [Bool.false_eq_true,if_false]
        have : H.supplier = H.lc := by unfold Heap.supplier Heap.lc; omega
        rw [a.current,this]
      · have bz : (s.getReg .x14 != 0) = true := by rw [side,e]; decide
        rw [x17,bz,Heap.hitLeft,if_pos e]
        simp only [if_true]
        have : H.other = H.lc := by unfold Heap.other Heap.lc; omega
        rw [sl,this]
    · rcases Nat.mod_two_eq_zero_or_one H.top.step with e | e
      · have bz : (s.getReg .x14 != 0) = false := by rw [side,e]; decide
        rw [x18,bz,Heap.hitRight,if_neg (show ¬ (H.top.step % 2 = 1) by omega)]
        simp only [Bool.false_eq_true,if_false]
        have : H.other = H.lc + 1 := by unfold Heap.other Heap.lc; omega
        rw [sl,this]
      · have bz : (s.getReg .x14 != 0) = true := by rw [side,e]; decide
        rw [x18,bz,Heap.hitRight,if_pos e]
        simp only [if_true]
        have : H.supplier = H.lc + 1 := by unfold Heap.supplier Heap.lc; omega
        rw [a.current,this]

end Row

/-- The partner slot index CUR points at. -/
def Heap.curIdx (l : Layer) (H : Heap) : ℕ := (H.top.cur.toNat - (lists l H.other).toNat) / 32

theorem curIdx_eq {c : ℕ} (ho : H.other < count l) (hc : c ≤ capacity l H.other)
    (e : H.top.cur = (recAddr l H.other c).truncate 32) : H.curIdx l = c := by
  have fit := lists_fit (l := l) ho
  have n := rec_toNat (l := l) ho hc
  unfold Heap.curIdx
  rw [e,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,n]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A restate changes only the active frame and keeps its records. -/
theorem restate_next (H : Heap) (st : ℕ) (cu : BitVec 32) : RowNext H (H.restate st cu) H.active :=
  ⟨rfl,fun j e => by rw [restate_frame,if_neg e],restate_recs H st cu H.active⟩

theorem restate_self (H : Heap) (st : ℕ) (cu : BitVec 32) :
    (H.restate st cu).frame H.active = ⟨H.top.recs,st,cu⟩ := by
  rw [restate_frame,if_pos rfl]

/-- A record address below the capacity is a nonzero 32-bit word. -/
theorem rec_trunc_ne {j c : ℕ} (hj : j < count l) (hc : c ≤ capacity l j) :
    (recAddr l j c).truncate 32 ≠ 0 := by
  intro e
  have fit := lists_fit (l := l) hj
  have lo := lists_low (l := l) (j := j) (by omega)
  have v := congrArg BitVec.toNat e
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,rec_toNat hj hc,
    Nat.mod_eq_of_lt (by omega)] at v
  have z : BitVec.toNat (0 : BitVec 32) = 0 := rfl
  omega

namespace Traverse
variable {h : Hash} {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}

/-- One row: a scan step and four loop steps per partner slot read. -/
def rowBook (n : ℕ) : Ledger := ⟨0,1,0,0,4 * n⟩

/-- The `row` rule below the root. -/
theorem row_step
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l))))
    (hitInv : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
      Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (deep : 2 ≤ H.active) :
    Step l I h Offer Inv ⟨H,.row,L⟩ s := by
  obtain ⟨⟨here,pc,hc,rr⟩,inv,sh⟩ := re
  change Shape l H none at sh
  have hA := here.active
  have one : H.active ≠ 1 := by omega
  have nf : ¬ capacity l H.active ≤ H.top.recs.length := by
    intro f; unfold seekCase at hc; rw [if_neg one,if_pos f] at hc; cases hc
  have nt : ¬ count l / 2 ≤ H.active := by
    intro f; unfold seekCase at hc; rw [if_neg one,if_neg nf,if_pos f] at hc; cases hc
  have join : H.active < count l / 2 := by omega
  have cz : H.top.cur ≠ 0 := row_cur hc
  have mk : H.made none H.active := (made_none H H.active).2 cz
  have room2 : (H.frame (2 * H.active)).recs.length ≤ capacity l (2 * H.active) :=
    here.real.room _ (by omega) (by omega)
  obtain ⟨dr,pr,bd⟩ := sh.row_facts (a := H.active) (by omega) join mk room2
  obtain ⟨c,c1,c2,ce⟩ := sh.cursor H.active (by omega) join cz
  have ho : H.other < count l := by unfold Heap.other; omega
  have rmO : (H.frame H.other).recs.length ≤ capacity l H.other :=
    here.real.room _ (by unfold Heap.other; omega) ho
  have cpr : H.rowEnd ≤ (H.frame H.other).recs.length := by
    have : (H.frame H.other).recs.length = H.rowEnd := pr
    omega
  have cle : c ≤ H.rowEnd := c2
  have cC : c ≤ capacity l H.other := by omega
  have ce' : H.top.cur = (recAddr l H.other c).truncate 32 := ce
  have ci := curIdx_eq ho cC ce'
  have fitO := lists_fit (l := l) ho
  have a : RowAt l I H s c := by
    refine ⟨here,pc,deep,join,by omega,rr.drawn,rr.partner,rr.step,rr.side,?_,dr,cle,cpr,bd⟩
    rw [rr.cursor,ce',ze_trunc _ (by rw [rec_toNat ho cC]; omega)]
  obtain ⟨t,k,pl,out⟩ := a.run
  obtain ⟨pre,trace⟩ := pl.quiet.sound h
  have entry : RowEntry H none H.active := .inl ⟨rfl,rfl⟩
  rcases out with ⟨at1,hk⟩ | ⟨i,hi,m,hk⟩
  · have sh' : Shape l H.advanced none :=
      sh.advance entry (by omega) join mk (restate_next _ _ _)
        (by unfold Heap.advanced; rw [restate_self]; rfl) (by unfold Heap.advanced; rw [restate_self])
    refine ⟨⟨H.advanced,.seek,L.add (rowBook (H.rowEnd - c))⟩,t,k,[],?_,⟨at1,?_,sh'⟩,pre,trace,?_⟩
    · have := remaining_advanced (l := l) (H := H) hA.1 join bd
      exact lex3_fst (show remaining l H.advanced < remaining l H by omega)
    · have := advInv H L inv; rwa [ci] at this
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · have capO : c + i + 1 ≤ capacity l H.other := by omega
    have sh' : Shape l (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)) none :=
      sh.hit entry (by omega) join mk (restate_next _ _ _)
        (by unfold Heap.cursored; rw [restate_self]; rfl) (c := c + i + 1) (by omega)
        (by change c + i + 1 ≤ H.rowEnd; omega)
        (by unfold Heap.cursored; rw [restate_self]; rfl) (rec_trunc_ne ho capO)
    refine ⟨⟨H.cursored ((recAddr l H.other (c + i + 1)).truncate 32),
      .matched (H.hitLeft (c + i)) (H.hitRight (c + i)),L.add (rowBook (i + 1))⟩,t,k,[],?_,
      ⟨m,?_,sh'⟩,pre,trace,?_⟩
    · exact lex3_snd (remaining_cursored (l := l) H _) (by simp [rank,weight])
    · have := hitInv H L i inv (by rw [ci]; exact hi); rwa [ci] at this
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

end Traverse

end Alias29.U2752.LogHeap.Logical
