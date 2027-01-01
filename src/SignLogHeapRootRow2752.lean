import SignLogHeapRuleResume2752
import SignLogSeekRootRun2752

/-!
The root row of the paid traversal, logical side (root addendum of `docs/reduction/RowShape2752.md`,
worker 2, 702fe93740), for both entries: a seek dispatch with a saved root CUR (`row` phase,
active 1) and the resume of an insertion at a root child (`resume` phase, active 2 or 3).

* `RootAt l I H s`: seek word 24 with active frame 1, the drawn and partner frame registers, the
  root STEP and side bit, the drawn record `STEP/2` present and the STEP bound. It reads the tag of
  the drawn record (`RootAt.label`: the root tag `H.rootTag` of `Shape`) and CUR (`RootAt.saved`).
* `RootAt.run`: for any bucket chain from the slot the helper selects (`rootSlot`), the machine
  root row `root_plain` of `SignLogSeekRootRun2752` ends either at `AtSeek l I H.advanced` (empty
  chain) or at the matched word with `H.cursored (trunc (y + 28))` realized, `y` the next bucket
  address, x17/x18 the drawn record and `y` ordered by the side bit.
* `RootHit l I H t`: the state handed to the offer after a root hit: `Realizes` at the matched
  word, active 1, `Shape l H none`, and the partner `y` in the root bucket list with CUR its link
  and x17/x18 as above.
* `Traverse.root_row_step`, `Traverse.root_resume_step`: the `row` rule at `H.active = 1` and the
  `resume` rule at `H.active < 4` of `SignLogHeapTraverse2752.Rules`. The saved entry continues the
  bucket list after `x` (`Chain.drop` along `U ++ [x]` of the root clause of `Shape`); the fresh
  entry starts at the head cell `cell l (pa 1) t` with CUR zero. A hit goes to `stopped` with the
  offer, an exhaustion to `seek` at the advanced heap. One root row is booked as `rowBook 0`
  (40 steps, covering the 27 of the row and the 6 of the pop). Rank: an advance lowers `remaining`;
  a hit keeps it and the weight drops to 0.

Named hypotheses of the two steps:
* `advInv`, `hitInv` (row) and `advInv`, `hitInv` (resume): the ledger invariant after an advance
  or a hit, with the booked ledger;
* `offer`: every `RootHit` state is accepted by `Offer`.

They are jointly satisfiable, by `Inv` and `Offer` always true.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span Kept loc word_eq_getWord32 stateAddr incWord current)
open LogHeads.Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState} {n j : ℕ} {xs : List Word} {d : Word}

theorem addr_one : addr 1 = (0x92040 : Word) := by decide

/-- A bucket chain read past a prefix and one more address. -/
theorem Chain.drop {s : MachineState} {d : Word} : ∀ {a : Word} {U : List Word} {x : Word}
    {V : List Word}, Chain s a (U ++ x :: V) d → Chain s (x + 28) V d
  | _, [], _, _, c => by
    cases c with
    | cons _ _ _ tail => exact tail
  | _, _ :: _, _, _, c => by
    cases c with
    | cons _ _ _ tail => exact Chain.drop tail

/-- An address of a bucket list: its link field fits 32 bits and is not zero. -/
theorem tagged_link {F : Frame} {b : ℕ} {x : Word} (hj : j < count l)
    (room : F.recs.length ≤ capacity l j) (m : x ∈ tagged l F j b) :
    ((x + 28).truncate 32).zeroExtend 64 = x + 28 ∧ (x + 28).truncate 32 ≠ 0 := by
  obtain ⟨k,hk,_,rfl⟩ := tagged_mem' m
  have fit := lists_fit (l := l) hj
  have low := lists_low (l := l) (j := j) (by omega)
  have r := rec_off (l := l) (off := 28) hj (lt_of_lt_of_le hk room) (by decide)
  have e28 : (28 : Word).toNat = 28 := rfl
  rw [e28] at r
  refine ⟨ze_trunc _ (by rw [r]; omega),fun e => ?_⟩
  have v := congrArg BitVec.toNat e
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,r,Nat.mod_eq_of_lt (by omega)] at v
  have z : BitVec.toNat (0 : BitVec 32) = 0 := rfl
  omega

/-- The root row at seek word 24. -/
structure RootAt (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) : Prop where
  here : Here l I H s
  pc : s.pc = loc (seekPC l) 24
  act : H.active = 1
  drawnReg : s.getReg .x9 = addr H.supplier
  partnerReg : s.getReg .x8 = addr H.other
  stepReg : s.getReg .x13 = (BitVec.ofNat 32 H.top.step).zeroExtend 64
  sideReg : s.getReg .x14 = TopSeek.side ((BitVec.ofNat 32 H.top.step).zeroExtend 64)
  drawn : H.top.step / 2 < (H.frame H.supplier).recs.length
  bound : H.top.step < 2 * capacity l 2 + 1

section Root
variable (a : RootAt l I H s)
include a

theorem RootAt.top : H.top = H.frame 1 := by unfold Heap.top; rw [a.act]

theorem RootAt.sup_dr : H.supplier = H.dr 1 := by
  unfold Heap.supplier Heap.dr; rw [a.top,a.act]

theorem RootAt.oth_pa : H.other = H.pa 1 := by
  unfold Heap.other Heap.pa; rw [a.top,a.act]

theorem RootAt.sup_lt : 2 ≤ H.supplier ∧ H.supplier < count l := by
  have := count_four l
  unfold Heap.supplier; rw [a.act]; omega

theorem RootAt.oth_lt : 2 ≤ H.other ∧ H.other < count l := by
  have := count_four l
  unfold Heap.other; rw [a.act]; omega

theorem RootAt.step_nat : (s.getReg .x13).toNat = H.top.step := by
  have cap := lists_fit (l := l) (j := 2) (by have := count_four l; omega)
  have b := a.bound
  rw [a.stepReg]
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem RootAt.disp : (TopSeek.displacement s).toNat = 32 * (H.top.step / 2) := by
  have e := a.step_nat
  have cap := lists_fit (l := l) (j := 2) (by have := count_four l; omega)
  have b := a.bound
  rw [TopSeek.displacement,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,e,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem RootAt.current : current s = recAddr l H.supplier (H.top.step / 2) := by
  obtain ⟨s2,hs⟩ := a.sup_lt
  have rm := a.here.real.room _ s2 hs
  have dr := a.drawn
  have fit := lists_fit (l := l) hs
  apply BitVec.eq_of_toNat_eq
  show (TopSeek.first s (s.getReg .x9) + TopSeek.displacement s).toNat = _
  rw [a.drawnReg,a.here.first (by omega) hs,BitVec.toNat_add,a.disp,rec_toNat hs (by omega)]
  omega

theorem RootAt.rootRec_eq (hk : H.top.step / 2 < (H.frame H.supplier).recs.length) :
    H.rootRec = (H.frame H.supplier).recs.get ⟨H.top.step / 2,hk⟩ := by
  unfold Heap.rootRec
  rw [← a.sup_dr,← a.top]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]

/-- The tag the helper reads is the root tag. -/
theorem RootAt.label : rootLabel s = H.rootRec.tag.zeroExtend 64 := by
  obtain ⟨s2,hs⟩ := a.sup_lt
  have rc := a.here.real.recs _ s2 hs _ a.drawn
  unfold rootLabel
  rw [a.current,pointer,rc.tag,a.rootRec_eq a.drawn]

/-- The CUR the helper reads. -/
theorem RootAt.saved : rootSaved s = H.top.cur.zeroExtend 64 := by
  unfold rootSaved
  rw [pointer,a.here.frame,a.here.real.cur _ a.here.active.1 a.here.active.2]
  rfl

theorem RootAt.input (ch : Chain s (rootSlot s) xs d) : RootIn l s xs d := by
  obtain ⟨s2,hs⟩ := a.sup_lt
  obtain ⟨o2,ho⟩ := a.oth_lt
  have rmS := a.here.real.room _ s2 hs
  have dr := a.drawn
  refine ⟨a.pc,a.here.real.regs.batch,?_,a.here.span,?_,?_,?_,?_,fun _ => ?_,ch⟩
  · rw [a.here.frame,a.here.real.regs.root,a.act,addr_one]
  · rw [a.partnerReg]; exact addr_span ho
  · rw [a.drawnReg]; exact addr_span hs
  · rw [a.current]; exact rec_span hs (by omega)
  · exact a.here.span.load 28 (by decide) (by decide)
  · rw [a.partnerReg]; exact (addr_span (l := l) ho).load 8 (by decide) (by decide)

/-- The root row: an exhausted chain advances STEP; a next address `y` is a hit with CUR its
link. -/
theorem RootAt.run_frame (ch : Chain s (rootSlot s) xs d) :
    ∃ t k, Plain l s t k ∧ k ≤ 27 ∧ Traverse.SearchKeep s t ∧
      ((xs = [] ∧ AtSeek l I H.advanced t) ∨
       ∃ y W, xs = y :: W ∧ Realizes l I (H.cursored ((y + 28).truncate 32)) t ∧
         t.pc = matchedPC l ∧ t.getReg .x4 = addr 1 ∧
         t.getReg .x17 = (if H.top.step % 2 = 1 then y else recAddr l H.supplier (H.top.step / 2)) ∧
         t.getReg .x18 = (if H.top.step % 2 = 1 then recAddr l H.supplier (H.top.step / 2) else y)) := by
  obtain ⟨t,k,pl,hk,ro1,ro2,out⟩ := root_plain (a.input ch)
  have hA := a.here.active
  have sa : stateAddr s = addr H.active + 24 := by rw [stateAddr,a.here.frame]
  have kp : Keeps s t := keeps_of ro1 (by decide)
  have x4 : t.getReg .x4 = addr H.active := ro2.trans a.here.frame
  have old0 : extractWord32 (s.getMem (addr H.active + 24)) 0 = BitVec.ofNat 32 H.top.step := by
    have old : s.getWord32 (addr H.active + 24) = BitVec.ofNat 32 H.top.step :=
      a.here.real.step _ hA.1 hA.2
    rw [← old,w32 (addr_span (l := l) hA.2).1 s 24,show alignToDword (24 : Word) = 24 by decide,
      show byteOffset (24 : Word) / 4 = 0 by decide]
  refine ⟨t,k,pl,hk,?_⟩
  rcases out with ⟨xe,tpc,st,keep⟩ | ⟨y,W,xe,tpc,tm,x17,x18⟩
  · rw [sa] at keep
    refine ⟨Traverse.SearchKeep.row hA.2 keep,.inl ⟨xe,?_⟩⟩
    rw [sa] at st
    have w0 : extractWord32 (t.getMem (addr H.active + 24)) 0 = BitVec.ofNat 32 (H.top.step + 1) := by
      rw [st,incWord,(WordMem.extractWord32_replaceWord32_other _ _).2,
        (WordMem.extractWord32_replaceWord32_same _ _).1]
      apply BitVec.eq_of_toNat_eq
      have e := a.step_nat
      have b := a.bound
      have cap := lists_fit (l := l) (j := 2) (by have := count_four l; omega)
      have one : BitVec.toNat (1 : Word) = 1 := rfl
      simp only [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,e,
        BitVec.toNat_ofNat,one]
      omega
    have w1 : extractWord32 (t.getMem (addr H.active + 24)) 1 = 0 := by
      rw [st,incWord]; exact (WordMem.extractWord32_replaceWord32_same _ _).2
    exact ⟨a.here.real.restate hA keep kp w0 w1,tpc,hA,x4⟩
  · have side : s.getReg .x14 = BitVec.ofNat 64 (H.top.step % 2) := by rw [a.sideReg,side_nat]
    have ga : ∀ x, t.getMem x =
        (s.setWord32 (s.getReg .x4 + 28) ((y + 28).truncate 32)).getMem x := fun x => by
      simp only [MachineState.getMem,tm]
    have al : alignToDword ((0x92040 : Word) + 28) = 0x92040 + 24 := by decide
    have bo : byteOffset ((0x92040 : Word) + 28) / 4 = 1 := by decide
    rw [a.here.frame,a.act,addr_one] at ga
    rw [MachineState.setWord32,al,bo] at ga
    have a24 : addr H.active + 24 = (0x92040 : Word) + 24 := by rw [a.act,addr_one]
    have keep (x : Word) (ne : x ≠ addr H.active + 24) : t.getMem x = s.getMem x := by
      rw [ga,MachineState.getMem_setMem_ne (by rw [a24] at ne; exact ne)]
    refine ⟨Traverse.SearchKeep.row hA.2 keep,.inr ?_⟩
    have at24 : t.getMem (addr H.active + 24) =
        replaceWord32 (s.getMem (addr H.active + 24)) 1 ((y + 28).truncate 32) := by
      rw [a24,ga,MachineState.getMem_setMem_eq]
    have w0 : extractWord32 (t.getMem (addr H.active + 24)) 0 = BitVec.ofNat 32 H.top.step := by
      rw [at24,(WordMem.extractWord32_replaceWord32_other _ _).2]; exact old0
    have w1 : extractWord32 (t.getMem (addr H.active + 24)) 1 = (y + 28).truncate 32 := by
      rw [at24,(WordMem.extractWord32_replaceWord32_same _ _).2]
    refine ⟨y,W,xe,a.here.real.restate hA keep kp w0 w1,tpc,by rw [x4,a.act],?_,?_⟩
    · rcases Nat.mod_two_eq_zero_or_one H.top.step with e | e
      · have bz : (s.getReg .x14 != 0) = false := by rw [side,e]; decide
        rw [x17,bz,if_neg (show ¬ (H.top.step % 2 = 1) by omega),a.current]
        simp only [Bool.false_eq_true,if_false]
      · have bz : (s.getReg .x14 != 0) = true := by rw [side,e]; decide
        rw [x17,bz,if_pos e]
        simp only [if_true]
    · rcases Nat.mod_two_eq_zero_or_one H.top.step with e | e
      · have bz : (s.getReg .x14 != 0) = false := by rw [side,e]; decide
        rw [x18,bz,if_neg (show ¬ (H.top.step % 2 = 1) by omega)]
        simp only [Bool.false_eq_true,if_false]
      · have bz : (s.getReg .x14 != 0) = true := by rw [side,e]; decide
        rw [x18,bz,if_pos e,a.current]
        simp only [if_true]

theorem RootAt.run_head (ch : Chain s (rootSlot s) xs d) :
    ∃ t k, Plain l s t k ∧ k ≤ 27 ∧ HeadFrame s t ∧
      ((xs = [] ∧ AtSeek l I H.advanced t) ∨
       ∃ y W, xs = y :: W ∧ Realizes l I (H.cursored ((y + 28).truncate 32)) t ∧
         t.pc = matchedPC l ∧ t.getReg .x4 = addr 1 ∧
         t.getReg .x17 = (if H.top.step % 2 = 1 then y else recAddr l H.supplier (H.top.step / 2)) ∧
         t.getReg .x18 = (if H.top.step % 2 = 1 then recAddr l H.supplier (H.top.step / 2) else y)) := by
  obtain ⟨t,k,pl,hk,mem,out⟩ := a.run_frame ch
  exact ⟨t,k,pl,hk,mem.1,out⟩

#print axioms RootAt.run_frame

theorem RootAt.run (ch : Chain s (rootSlot s) xs d) :
    ∃ t k, Plain l s t k ∧ k ≤ 27 ∧
      ((xs = [] ∧ AtSeek l I H.advanced t) ∨
       ∃ y W, xs = y :: W ∧ Realizes l I (H.cursored ((y + 28).truncate 32)) t ∧
         t.pc = matchedPC l ∧ t.getReg .x4 = addr 1 ∧
         t.getReg .x17 = (if H.top.step % 2 = 1 then y else recAddr l H.supplier (H.top.step / 2)) ∧
         t.getReg .x18 = (if H.top.step % 2 = 1 then recAddr l H.supplier (H.top.step / 2) else y)) := by
  obtain ⟨t,k,pl,hk,_,out⟩ := a.run_head ch
  exact ⟨t,k,pl,hk,out⟩

#print axioms RootAt.run_head
#print axioms RootAt.run

end Root

/-- The state after a hit of the root row, handed to the offer. -/
structure RootHit (l : Layer) (I : Inputs) (H : Heap) (t : MachineState) : Prop where
  real : Realizes l I H t
  pc : t.pc = matchedPC l
  act : H.active = 1
  frame : t.getReg .x4 = addr 1
  shape : Shape l H none
  partner : ∃ y, y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag ∧
    (H.frame 1).cur = (y + 28).truncate 32 ∧
    t.getReg .x17 = (if (H.frame 1).step % 2 = 1 then y else recAddr l (H.dr 1) ((H.frame 1).step / 2)) ∧
    t.getReg .x18 = (if (H.frame 1).step % 2 = 1 then recAddr l (H.dr 1) ((H.frame 1).step / 2) else y)

theorem restate_one {H : Heap} (one : H.active = 1) (st : ℕ) (cu : BitVec 32) :
    (H.restate st cu).frame 1 = ⟨H.top.recs,st,cu⟩ := by
  have e := restate_self H st cu
  rw [one] at e
  exact e

/-- The root hit realized at the cursored heap is a `RootHit`, given the shape there. -/
theorem RootAt.hit (a : RootAt l I H s) {y : Word} {t : MachineState}
    (mem : y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag)
    (real : Realizes l I (H.cursored ((y + 28).truncate 32)) t) (pc : t.pc = matchedPC l)
    (x4 : t.getReg .x4 = addr 1)
    (x17 : t.getReg .x17 = (if H.top.step % 2 = 1 then y else recAddr l H.supplier (H.top.step / 2)))
    (x18 : t.getReg .x18 = (if H.top.step % 2 = 1 then recAddr l H.supplier (H.top.step / 2) else y))
    (sh : Shape l (H.cursored ((y + 28).truncate 32)) none) :
    RootHit l I (H.cursored ((y + 28).truncate 32)) t := by
  have f1 := restate_one (H := H) a.act H.top.step ((y + 28).truncate 32)
  have st1 : ((H.cursored ((y + 28).truncate 32)).frame 1).step = (H.frame 1).step := by
    unfold Heap.cursored; rw [f1,a.top]
  have fr (j : ℕ) : ((H.cursored ((y + 28).truncate 32)).frame j).recs = (H.frame j).recs := by
    unfold Heap.cursored; rw [restate_recs]
  obtain ⟨_,_,tl⟩ := root_eqs (l := l) st1 fr
  have drE : (H.cursored ((y + 28).truncate 32)).dr 1 = H.dr 1 := by unfold Heap.dr; rw [st1]
  refine ⟨real,pc,by unfold Heap.cursored; rw [restate_active]; exact a.act,x4,sh,
    ⟨y,by rw [tl]; exact mem,by unfold Heap.cursored; rw [f1],?_,?_⟩⟩
  · rw [x17,st1,drE,a.top,a.sup_dr]
  · rw [x18,st1,drE,a.top,a.sup_dr]

namespace Traverse
variable {h : Hash} {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}

/-- The `row` rule at the root (a saved root CUR). -/
theorem root_row_step
    (advInv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.row,L⟩ s) (one : H.active = 1) :
    Step l I h Offer Inv ⟨H,.row,L⟩ s := by
  obtain ⟨⟨here,pc,hc,rr⟩,inv,sh⟩ := re
  change Shape l H none at sh
  have t1 : H.top = H.frame 1 := by unfold Heap.top; rw [one]
  have hc2 : 1 < count l / 2 := by have := count_four l; omega
  have cz : (H.frame 1).cur ≠ 0 := t1 ▸ row_cur hc
  have mk : H.made none 1 := (made_none H 1).2 cz
  have room2 : (H.frame (2 * 1)).recs.length ≤ capacity l (2 * 1) :=
    here.real.room _ (by omega) (by have := count_four l; omega)
  obtain ⟨dr,_,bd⟩ := sh.row_facts (a := 1) le_rfl hc2 mk room2
  have sup1 : H.supplier = H.dr 1 := by unfold Heap.supplier Heap.dr; rw [t1,one]
  have oth1 : H.other = H.pa 1 := by unfold Heap.other Heap.pa; rw [t1,one]
  have a : RootAt l I H s :=
    ⟨here,pc,one,rr.drawn,rr.partner,rr.step,rr.side,by rw [sup1,t1]; exact dr,by rw [t1]; exact bd⟩
  have tag := sh.root.1 mk
  obtain ⟨U,x,V,split,ce⟩ := sh.root.2 cz
  have p23 : H.pa 1 = 2 ∨ H.pa 1 = 3 := by unfold Heap.pa; omega
  have pl : H.pa 1 < count l := by have := count_four l; omega
  have roomP := here.real.room _ (by omega) pl
  obtain ⟨d,ch⟩ := here.real.chains _ p23 _ tag
  rw [split] at ch
  have ch' := Chain.drop ch
  have xm : x ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [split]; simp
  obtain ⟨xz,_⟩ := tagged_link pl roomP xm
  have slot : rootSlot s = x + 28 := by
    have sv : rootSaved s = x + 28 := by rw [a.saved,t1,ce,xz]
    have nz : rootSaved s ≠ 0 := by
      rw [a.saved,t1]
      intro e
      apply cz
      have := congrArg BitVec.toNat e
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at this
      have lt := (H.frame 1).cur.isLt
      have z64 : BitVec.toNat (0 : Word) = 0 := rfl
      have z : BitVec.toNat (0 : BitVec 32) = 0 := rfl
      apply BitVec.eq_of_toNat_eq
      rw [z]; omega
    unfold rootSlot; rw [if_neg nz,sv]
  rw [← slot] at ch'
  obtain ⟨t,k,pl0,hk,out⟩ := a.run ch'
  obtain ⟨pre,trace⟩ := pl0.quiet.sound h
  have entry : RowEntry H none 1 := .inl ⟨rfl,one.symm⟩
  have rn (st : ℕ) (cu : BitVec 32) : RowNext H (H.restate st cu) 1 := by
    have e := restate_next H st cu; rw [one] at e; exact e
  rcases out with ⟨_,at1⟩ | ⟨y,W,xe,real,tpc,x4,x17,x18⟩
  · have sh' : Shape l H.advanced none :=
      sh.advance entry le_rfl hc2 mk (rn _ _)
        (by unfold Heap.advanced; rw [restate_one one]; show H.top.step + 1 = _; rw [t1])
        (by unfold Heap.advanced; rw [restate_one one])
    refine ⟨⟨H.advanced,.seek,L.add (rowBook 0)⟩,t,k,[],?_,⟨at1,advInv H L inv,sh'⟩,pre,trace,?_⟩
    · have := remaining_advanced (l := l) (H := H) (by omega) (by rw [one]; exact hc2)
        (by rw [one,t1]; exact bd)
      exact lex3_fst (show remaining l H.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · subst xe
    have split' : tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = (U ++ [x]) ++ y :: W := by
      rw [split]; simp
    have ym : y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [split']; simp
    obtain ⟨_,ynz⟩ := tagged_link pl roomP ym
    have sh' : Shape l (H.cursored ((y + 28).truncate 32)) none :=
      sh.rootHit entry mk (rn _ _)
        (by unfold Heap.cursored; rw [restate_one one]; show H.top.step = _; rw [t1]) split'
        (by unfold Heap.cursored; rw [restate_one one]) ynz
    refine ⟨⟨H.cursored ((y + 28).truncate 32),.stopped,L.add (rowBook 0)⟩,t,k,[],?_,
      ⟨.inr (offer _ t (a.hit ym real tpc x4 x17 x18 sh')),hitInv H L _ inv,trivial⟩,pre,trace,?_⟩
    · exact lex3_snd (remaining_cursored (l := l) H _) (by simp [rank,weight])
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

/-- The `resume` rule into the root row (an insertion at a root child). -/
theorem root_resume_step
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0)))
    (hitInv : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (low : H.active < 4) :
    Step l I h Offer Inv ⟨H,.resume n,L⟩ s := by
  obtain ⟨at0,inv,sh⟩ := re
  change AtResume l I H s n at at0
  change Shape l H (some n) at sh
  obtain ⟨two,dA,c0,_,_⟩ := sh.resume_facts
  have hA := at0.active
  have half : H.active / 2 = 1 := by omega
  have hc2 : 1 < count l / 2 := by have := count_four l; omega
  have c4 := count_four l
  -- the pop to the root
  have pa := parent_addr at0.real at0.frame (by omega) hA.2
  have bb : (H.frame (H.active / 2)).step % 2 < 2 := Nat.mod_lt _ (by decide)
  have dA' : H.active = 2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2 := dA.symm
  have sib : s.getReg .x4 ^^^ 64 = addr (H.pa (H.active / 2)) := by
    have e : addr H.active = addr (2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2) :=
      congrArg addr dA'
    rw [at0.frame,e]
    exact sibling_addr (l := l) bb (by omega)
  have pl : H.pa (H.active / 2) < count l := by unfold Heap.pa; omega
  obtain ⟨u,run,upc,kp,x4,x9,x8,x13,x14,_⟩ := (LogHeap.Seek.shared l).resume at0.pc
    (by rw [at0.frame]; exact addr_span (l := l) hA.2) (by rw [pa]; exact addr_span (l := l) (by omega))
    (by rw [sib]; exact addr_span (l := l) pl)
  have pln := seek_plain run
  have real := (at0.real.congr kp.mem (keeps_kept kp)).popped
  have mk : H.made (some n) 1 := .inr ⟨rfl,half.symm⟩
  have room2 : (H.frame (2 * 1)).recs.length ≤ capacity l (2 * 1) := at0.real.room _ (by omega) (by omega)
  obtain ⟨dr,_,bd⟩ := sh.row_facts (a := 1) le_rfl hc2 mk room2
  have pt : H.popped.top = H.frame 1 := by rw [popped_top,half]
  have pact : H.popped.active = 1 := half
  have supE : H.popped.supplier = H.active := by
    unfold Heap.supplier; rw [popped_top]; exact dA'.symm
  have sup1 : H.popped.supplier = H.dr 1 := by unfold Heap.supplier Heap.dr; rw [pt,pact]
  have a : RootAt l I H.popped u := by
    refine ⟨⟨real,⟨by rw [pact],by rw [pact]; omega⟩,by rw [x4,pa]; rfl⟩,upc,pact,
      by rw [x9,at0.frame,supE],by rw [x8,sib]; rfl,
      by rw [x13,pa,step_word at0.real (by omega) (by omega)]; rfl,
      by rw [x14,pa,step_word at0.real (by omega) (by omega)]; rfl,
      by rw [sup1,pt]; exact dr,by rw [pt]; exact bd⟩
  -- the fresh entry: the head cell of the root tag's bucket
  have tag : H.rootTag < 128 := sh.root.1 mk
  have p23 : H.pa 1 = 2 ∨ H.pa 1 = 3 := by unfold Heap.pa; omega
  have pl1 : H.pa 1 < count l := by omega
  obtain ⟨d,ch⟩ := real.chains _ p23 _ tag
  have c01 : (H.frame 1).cur = 0 := by rw [← half]; exact c0
  have oth1 : H.popped.other = H.pa 1 := by unfold Heap.other Heap.pa; rw [pt,pact]
  have slot : rootSlot u = cell l (H.pa 1) H.rootTag := by
    have sv : rootSaved u = 0 := by rw [a.saved,pt,c01]; rfl
    have ptr : pointer u (u.getReg .x8 + 8) = LogHeap.heads l (H.pa 1) := by
      unfold pointer
      rw [a.partnerReg,oth1,(real.static _ (by omega) pl1).limit]
      refine ze_trunc _ ?_
      have := lists_fit (l := l) pl1
      rw [limit_nat pl1]; omega
    have lab : rootLabel u <<< (2 : Nat) = w (4 * H.rootTag) := by
      rw [a.label]
      have rp : H.popped.rootRec = H.rootRec := rfl
      rw [rp]
      apply BitVec.eq_of_toNat_eq
      unfold Heap.rootTag at tag ⊢
      rw [BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth]
      omega
    unfold rootSlot
    rw [if_pos sv,ptr,lab]
    rfl
  have ch' : Chain u (rootSlot u) (tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag) d := by
    rw [slot]; exact ch
  obtain ⟨t,k,pl0,hk,out⟩ := a.run ch'
  obtain ⟨pre,trace⟩ := (pln.trans pl0).quiet.sound h
  have entry : RowEntry H (some n) 1 := .inr ⟨rfl,two,half.symm⟩
  have rn (st : ℕ) (cu : BitVec 32) : RowNext H (H.popped.restate st cu) 1 := by
    have e := popped_next H st cu; rw [half] at e; exact e
  have po (st : ℕ) (cu : BitVec 32) : (H.popped.restate st cu).frame 1 = ⟨(H.frame 1).recs,st,cu⟩ := by
    have e := popped_self H st cu; rw [half] at e; exact e
  rcases out with ⟨_,at1⟩ | ⟨y,W,xe,realT,tpc,x4',x17,x18⟩
  · have sh' : Shape l H.popped.advanced none :=
      sh.advance entry le_rfl hc2 mk (rn _ _)
        (by unfold Heap.advanced; rw [po]; show H.popped.top.step + 1 = _; rw [pt])
        (by unfold Heap.advanced; rw [po])
    refine ⟨⟨H.popped.advanced,.seek,L.add (rowBook 0)⟩,t,6 + k,[],?_,
      ⟨at1,advInv H L inv,sh'⟩,pre,trace,?_⟩
    · have := remaining_advanced (l := l) (H := H.popped) (by rw [pact]) (by rw [pact]; exact hc2)
        (by rw [pact,pt]; exact bd)
      rw [remaining_popped] at this
      exact lex3_fst (show remaining l H.popped.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · have split' : tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag = [] ++ y :: W := by
      rw [xe]; rfl
    have ym : y ∈ tagged l (H.frame (H.pa 1)) (H.pa 1) H.rootTag := by rw [xe]; simp
    have roomP := at0.real.room _ (by omega) pl1
    obtain ⟨_,ynz⟩ := tagged_link pl1 roomP ym
    have sh' : Shape l (H.popped.cursored ((y + 28).truncate 32)) none :=
      sh.rootHit entry mk (rn _ _)
        (by unfold Heap.cursored; rw [po]; show H.popped.top.step = _; rw [pt]) split'
        (by unfold Heap.cursored; rw [po]) ynz
    have ym' : y ∈ tagged l (H.popped.frame (H.popped.pa 1)) (H.popped.pa 1) H.popped.rootTag := ym
    refine ⟨⟨H.popped.cursored ((y + 28).truncate 32),.stopped,L.add (rowBook 0)⟩,t,6 + k,[],?_,
      ⟨.inr (offer _ t (a.hit ym' realT tpc x4' x17 x18 sh')),hitInv H L _ inv,trivial⟩,pre,trace,?_⟩
    · refine lex3_snd ?_ (by simp [rank,weight])
      change remaining l (H.popped.cursored _) = remaining l H
      rw [remaining_cursored,remaining_popped]
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

end Traverse

end Alias29.U2752.LogHeap.Logical
