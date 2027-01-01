import SignLogHeapRuleRow2752

/-!
Phase rule 5 of the paid traversal, below the root: the resume after an insertion (cost plan H5).

At seek word 18 after an insertion at slot `n` of the active frame `A` (`AtResume`), the window
pops to the parent `a = A/2` (`Window.resume`, 6 steps). x9 is the old child `A` (the drawn child),
x8 its sibling `A ^^^ 1` (the partner), x13/x14 the parent's STEP and side bit, and x16 the
sibling's first slot. That is `RowAt` at the popped heap `H.popped` with `c = 0`.

* `Heap.popped`: the heap with the active index moved to the parent; `Realizes.popped`.
* `sibling_addr`: `addr (2a + b) ^^^ 64 = addr (2a + (1 − b))`. `parent_addr`: offset 20 of frame
  `j` is `addr (j/2)`.
* `ResumeAt.row`: the `RowAt` at the popped parent from `AtResume` and `Shape l H (some n)`
  (`Shape.resume_facts`, `Shape.row_facts`).
* `Traverse.resume_step`: the `resume` rule of `SignLogHeapTraverse2752.Rules` for `4 ≤ H.active`
  (the parent is below the root). An advance goes to `seek` at `H.popped.advanced`; a hit goes
  to `matched` at `H.popped.cursored`. Booking `rowBook n` as for a row; the 6 pop steps fit in the
  scan's 40 fixed steps. Rank: an advance lowers `remaining`; a hit keeps it, and the weight drops
  from 4 to 1. Shapes: `Shape.advance` and `Shape.hit` with the entry `a = A/2`.

Hypotheses of `resume_step`, both named and ledger-only:
* `advInv`, `hitInv`: `Inv` after the popped advance or hit, with the booked ledger.

They are jointly satisfiable, by `Inv` always true. A resume into the root row (`A = 2, 3`) goes
through the indexed helper scan and is not covered here.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span Kept loc word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState} {n j : ℕ}

theorem count_even (l : Layer) : count l % 2 = 0 := by cases l <;> decide

/-- The heap with the active index at the parent. -/
def Heap.popped (H : Heap) : Heap := { H with active := H.active / 2 }

theorem Realizes.popped (r : Realizes l I H s) : Realizes l I H.popped s :=
  ⟨r.static,r.finish,r.step,r.cur,r.room,r.root,r.recs,r.chains,r.triples,r.tree,
    ⟨r.regs.state,r.regs.control,r.regs.mode,r.regs.root,r.regs.batch,r.regs.packet,
      r.regs.size,r.regs.output,r.regs.veto,r.regs.radix⟩⟩

private theorem odd_xor_one (m r : ℕ) (hr : r < 2) : (2 * m + r) ^^^ 1 = 2 * m + (1 - r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> simp
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ]
    have a : (2 * m + r) / 2 = m := by omega
    have b : (2 * m + (1 - r)) / 2 = m := by omega
    rw [a,b,show (1 : ℕ) / 2 = 0 from rfl,Nat.zero_testBit,Bool.xor_false]

private theorem xor64 (m r : ℕ) (hr : r < 2) : (64 * (2 * m + r)) ^^^ 64 = 64 * (2 * m + (1 - r)) := by
  have e (x : ℕ) : 64 * x = x <<< 6 := by rw [Nat.shiftLeft_eq]; ring
  rw [e,e,show (64 : ℕ) = 1 <<< 6 from rfl,← Nat.shiftLeft_xor_distrib,odd_xor_one m r hr]

/-- The sibling frame: bit 6 of the frame address is the child's side. -/
theorem sibling_addr {a b : ℕ} (hb : b < 2) (ha : 2 * a + 1 < count l) :
    addr (2 * a + b) ^^^ 64 = addr (2 * a + (1 - b)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor,addr_lt (l := l) (by omega),addr_lt (l := l) (by omega),show (64 : Word).toNat = 64 from rfl]
  have e1 : 0x92000 + 64 * (2 * a + b) = 64 * (2 * (4672 + a) + b) := by ring
  have e2 : 0x92000 + 64 * (2 * a + (1 - b)) = 64 * (2 * (4672 + a) + (1 - b)) := by ring
  rw [e1,e2,xor64 _ _ hb]

private theorem parent_nat (j : ℕ) (hj : j < 1984) :
    (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000 : Word).toNat = 0x92000 + 64 * (j / 2) := by
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,w,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  change (j / 2 ^ 1 * 2 ^ 6 % 2 ^ 64 + 0x92000) % 2 ^ 64 = _
  omega

/-- Offset 20 of frame `j` holds the parent frame's address. -/
theorem parent_addr (r : Realizes l I H s) (x4 : s.getReg .x4 = addr j) (h1 : 1 ≤ j)
    (hj : j < count l) : TopSeek.field s 20 = addr (j / 2) := by
  have := LowerFrames.count_le l
  rw [field_at x4 hj,show addr j + BitVec.ofNat 64 20 = addr j + 20 from rfl,
    (r.static _ h1 hj).parent]
  rw [ze_trunc _ (by rw [parent_nat _ (by omega)]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [parent_nat _ (by omega),addr_lt (l := l) (by omega)]

/-- STEP of frame `j`, read at its address. -/
theorem step_word (r : Realizes l I H s) (h1 : 1 ≤ j) (hj : j < count l) :
    TopSeek.word s (addr j) 24 = (BitVec.ofNat 32 (H.frame j).step).zeroExtend 64 := by
  rw [word_eq_getWord32 (addr_span (l := l) hj).1,show addr j + BitVec.ofNat 64 24 = addr j + 24 from rfl,
    r.step _ h1 hj]

/-- The first slot of frame `j`. -/
theorem first_slot (r : Realizes l I H s) (h1 : 1 ≤ j) (hj : j < count l) :
    TopSeek.first s (addr j) = recAddr l j 0 := by
  have st := (r.static _ h1 hj).start
  have fit := lists_fit (l := l) hj
  have z : addr j + (0 : Word) = addr j := BitVec.add_zero _
  have e : TopSeek.first s (addr j) = TopSeek.word s (addr j) 0 := by
    rw [TopSeek.first,TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0 by decide,
      show byteOffset (BitVec.ofNat 64 0) / 4 = 0 by decide,z]
  rw [e,word_eq_getWord32 (addr_span (l := l) hj).1,show addr j + BitVec.ofNat 64 0 = addr j + 0 from rfl,st,
    ze_trunc _ (by omega),recAddr,show w (32 * 0) = 0 from rfl]
  exact (BitVec.add_zero _).symm

theorem popped_top (H : Heap) : H.popped.top = H.frame (H.active / 2) := rfl

/-- The row at the popped parent. -/
theorem resume_row_frame (at0 : AtResume l I H s n) (sh : Shape l H (some n)) (d4 : 4 ≤ H.active) :
    ∃ t, Plain l s t 6 ∧ Traverse.SearchKeep s t ∧ RowAt l I H.popped t 0 := by
  obtain ⟨two,dA,c0,rmA,len⟩ := sh.resume_facts
  have hA := at0.active
  have hA2 := hA.2
  have ce := count_even l
  have a1 : 1 ≤ H.active / 2 := by omega
  have ja : H.active / 2 < count l / 2 := by omega
  have pa := parent_addr at0.real at0.frame (by omega) hA.2
  have bb : (H.frame (H.active / 2)).step % 2 < 2 := Nat.mod_lt _ (by decide)
  have dA' : H.active = 2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2 := dA.symm
  have sib : s.getReg .x4 ^^^ 64 = addr (H.pa (H.active / 2)) := by
    have e : addr H.active = addr (2 * (H.active / 2) + (H.frame (H.active / 2)).step % 2) :=
      congrArg addr dA'
    rw [at0.frame,e]
    exact sibling_addr (l := l) bb (by omega)
  have pl : H.pa (H.active / 2) < count l := by unfold Heap.pa; omega
  obtain ⟨t,run,pc,kp,x4,x9,x8,x13,x14,x16⟩ := (LogHeap.Seek.shared l).resume at0.pc
    (by rw [at0.frame]; exact addr_span (l := l) hA.2) (by rw [pa]; exact addr_span (l := l) (by omega))
    (by rw [sib]; exact addr_span (l := l) pl)
  have pln := seek_plain run
  have real := (at0.real.congr kp.mem (keeps_kept kp)).popped
  have mk : H.made (some n) (H.active / 2) := .inr ⟨rfl,rfl⟩
  have room2 : (H.frame (2 * (H.active / 2))).recs.length ≤ capacity l (2 * (H.active / 2)) :=
    at0.real.room _ (by omega) (by omega)
  obtain ⟨dr,pr,bd⟩ := sh.row_facts a1 ja mk room2
  have supE : H.popped.supplier = H.active := by
    unfold Heap.supplier; rw [popped_top]; exact dA'.symm
  have othE : H.popped.other = H.pa (H.active / 2) := rfl
  refine ⟨t,pln,Traverse.SearchKeep.of_mem kp.mem,⟨⟨real,⟨a1,(by change H.active / 2 < count l; omega)⟩,x4.trans pa⟩,pc,(by change 2 ≤ H.active / 2; omega),ja,
    ?_,?_,?_,?_,?_,?_,?_,Nat.zero_le _,?_,bd⟩⟩
  · change (H.frame (H.active / 2)).recs.length < _
    exact rmA (by omega)
  · rw [x9,at0.frame,supE]
  · rw [x8,sib]; rfl
  · rw [x13,pa,step_word at0.real a1 (by omega)]; rfl
  · rw [x14,pa,step_word at0.real a1 (by omega)]; rfl
  · rw [x16,sib,first_slot at0.real (by unfold Heap.pa; omega) pl]; rfl
  · rw [supE]; exact dA ▸ dr
  · change Heap.rowEnd _ ≤ (H.frame (H.pa (H.active / 2))).recs.length
    unfold Heap.rowEnd; rw [popped_top,pr]

theorem resume_row_head (at0 : AtResume l I H s n) (sh : Shape l H (some n)) (d4 : 4 ≤ H.active) :
    ∃ t, Plain l s t 6 ∧ HeadFrame s t ∧ RowAt l I H.popped t 0 := by
  obtain ⟨t,pl,mem,out⟩ := resume_row_frame at0 sh d4
  exact ⟨t,pl,mem.1,out⟩

#print axioms resume_row_frame

theorem resume_row (at0 : AtResume l I H s n) (sh : Shape l H (some n)) (d4 : 4 ≤ H.active) :
    ∃ t, Plain l s t 6 ∧ RowAt l I H.popped t 0 := by
  obtain ⟨t,pl,_,out⟩ := resume_row_head at0 sh d4
  exact ⟨t,pl,out⟩

#print axioms resume_row_head
#print axioms resume_row

theorem popped_next (H : Heap) (st : ℕ) (cu : BitVec 32) :
    RowNext H (H.popped.restate st cu) (H.active / 2) :=
  ⟨rfl,fun j e => by rw [restate_frame,if_neg (show ¬ j = H.popped.active from e)]; rfl,
    restate_recs H.popped st cu (H.active / 2)⟩

theorem popped_self (H : Heap) (st : ℕ) (cu : BitVec 32) :
    (H.popped.restate st cu).frame (H.active / 2) = ⟨(H.frame (H.active / 2)).recs,st,cu⟩ :=
  restate_self H.popped st cu

theorem remaining_popped (H : Heap) : remaining l H.popped = remaining l H := rfl

namespace Traverse
variable {h : Hash} {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}

/-- The `resume` rule with the parent below the root. -/
theorem resume_step
    (advInv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd)))
    (hitInv : ∀ H L i, Inv H L → i < H.popped.rowEnd →
      Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (re : Real l I Offer Inv ⟨H,.resume n,L⟩ s) (d4 : 4 ≤ H.active) :
    Step l I h Offer Inv ⟨H,.resume n,L⟩ s := by
  obtain ⟨at0,inv,sh⟩ := re
  change AtResume l I H s n at at0
  change Shape l H (some n) at sh
  obtain ⟨two,dA,_,_,_⟩ := sh.resume_facts
  have hA2 := at0.active.2
  have ce := count_even l
  have a1 : 1 ≤ H.active / 2 := by omega
  have ja : H.active / 2 < count l / 2 := by omega
  have mk : H.made (some n) (H.active / 2) := .inr ⟨rfl,rfl⟩
  have entry : RowEntry H (some n) (H.active / 2) := .inr ⟨rfl,two,rfl⟩
  obtain ⟨u,pl0,a⟩ := resume_row at0 sh d4
  have bd := a.bound
  have pr := a.partners
  have ho := a.other_lt
  have rmO : (H.popped.frame H.popped.other).recs.length ≤ capacity l H.popped.other :=
    a.here.real.room _ (by unfold Heap.other; change 2 ≤ 2 * (H.active / 2) + _; omega) ho
  obtain ⟨t,k,pl,out⟩ := a.run
  obtain ⟨pre,trace⟩ := (pl0.trans pl).quiet.sound h
  rcases out with ⟨at1,hk⟩ | ⟨i,hi,m,hk⟩
  · have sh' : Shape l H.popped.advanced none :=
      sh.advance entry a1 ja mk (popped_next _ _ _)
        (by unfold Heap.advanced; rw [popped_self]; rfl) (by unfold Heap.advanced; rw [popped_self])
    refine ⟨⟨H.popped.advanced,.seek,L.add (rowBook H.popped.rowEnd)⟩,t,6 + k,[],?_,
      ⟨at1,advInv H L inv,sh'⟩,pre,trace,?_⟩
    · have := remaining_advanced (l := l) (H := H.popped) a1 ja bd
      rw [remaining_popped] at this
      exact lex3_fst (show remaining l H.popped.advanced < remaining l H by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega
  · have e : (0 : ℕ) + i + 1 = i + 1 := by omega
    have capO : 0 + i + 1 ≤ capacity l H.popped.other := by omega
    have sh' : Shape l (H.popped.cursored ((recAddr l H.popped.other (0 + i + 1)).truncate 32)) none :=
      sh.hit entry (by omega) ja mk (popped_next _ _ _)
        (by unfold Heap.cursored; rw [popped_self]; rfl) (c := 0 + i + 1) (by omega)
        (by change 0 + i + 1 ≤ H.popped.rowEnd; omega)
        (by unfold Heap.cursored; rw [popped_self]; rfl) (rec_trunc_ne ho capO)
    refine ⟨⟨H.popped.cursored ((recAddr l H.popped.other (0 + i + 1)).truncate 32),
      .matched (H.popped.hitLeft (0 + i)) (H.popped.hitRight (0 + i)),L.add (rowBook (i + 1))⟩,
      t,6 + k,[],?_,⟨m,?_,sh'⟩,pre,trace,?_⟩
    · refine lex3_snd ?_ (by simp [rank,weight])
      change remaining l (H.popped.cursored _) = remaining l H
      rw [remaining_cursored,remaining_popped]
    · change Inv (H.popped.cursored ((recAddr l H.popped.other (0 + i + 1)).truncate 32)) _
      rw [e]; exact hitInv H L i inv (by omega)
    · rw [Ledger.steps_add]; simp only [rowBook,Ledger.steps,fixedCost]; omega

end Traverse

end Alias29.U2752.LogHeap.Logical
