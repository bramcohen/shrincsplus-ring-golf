import SignLogHeapRuleRow2752

/-!
The row below the root with its first equal partner exposed (deterministic restatement, see
`docs/reduction/LowerSearchDet2752.md`).

* `Heap.drawnTag H`, `Heap.partTag H j`: the tag of the drawn supplier record `STEP/2` and of
  partner record `j`, read from the logical heap.
* `label_rec`: under `Realizes`, the machine label of a live record is its tag.
* `RowAt.run_det`: `RowAt.run` with the label facts kept. An advance has no partner in
  `[c, rowEnd)` with the drawn tag; a hit at `c + i` has none in `[c, c + i)` and an equal tag at
  `c + i`.
* `firstHit p n`: the first `i < n` with `p i`, and its two characterizations `firstHit_none`,
  `firstHit_some`. `RowAt.run_det` makes the row's outcome
  `firstHit (fun j => H.partTag (c + j) == H.drawnTag) (H.rowEnd - c)`.

Hypotheses: none beyond `RowAt`.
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

/-- The tag of the drawn supplier record. -/
def Heap.drawnTag (H : Heap) : BitVec 32 :=
  ((H.frame H.supplier).recs.getD (H.top.step / 2) ⟨0,0,0,0,0,0⟩).tag

/-- The tag of partner record `j`. -/
def Heap.partTag (H : Heap) (j : ℕ) : BitVec 32 :=
  ((H.frame H.other).recs.getD j ⟨0,0,0,0,0,0⟩).tag

theorem ze32_inj {x y : BitVec 32} (e : x.zeroExtend 64 = y.zeroExtend 64) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat e
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at this
  have := x.isLt; have := y.isLt
  omega

theorem label_rec (r : Realizes l I H s) (hj2 : 2 ≤ j) (hj : j < count l)
    (hk : k < (H.frame j).recs.length) :
    TopSeek.label s (recAddr l j k) = ((H.frame j).recs.getD k ⟨0,0,0,0,0,0⟩).tag.zeroExtend 64 := by
  have rm := r.room j hj2 hj
  have al : (recAddr l j k).toNat % 8 = 0 := by
    rw [rec_toNat hj (by omega)]
    have := lists_align (l := l) (j := j) (by omega)
    omega
  have rr := (r.recs j hj2 hj k hk).tag
  rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk] at rr
  unfold TopSeek.label TopSeek.word
  rw [show (BitVec.ofNat 64 24 : Word) = (24 : Word) from rfl,← w32 al s 24,rr]

section Row
variable {c : ℕ}

theorem RowAt.drawn_label (a : RowAt l I H s c) :
    TopSeek.label s (TopSeek.current s) = H.drawnTag.zeroExtend 64 := by
  rw [a.current]
  exact label_rec a.here.real a.sup_two a.sup_lt a.drawn

theorem RowAt.part_label (a : RowAt l I H s c) {j : ℕ} (hj : j < H.rowEnd - c) :
    TopSeek.label s (slot s j) = (H.partTag (c + j)).zeroExtend 64 := by
  have pr := a.partners
  have rm := a.here.real.room _ a.other_two a.other_lt
  rw [a.slotEq (i := j) (by omega)]
  exact label_rec a.here.real a.other_two a.other_lt (by omega)

theorem RowAt.tag_ne (a : RowAt l I H s c) {n j : ℕ} (hn : n ≤ H.rowEnd - c)
    (skip : skipLabels s n) (hj : j < n) :
    H.partTag (c + j) ≠ H.drawnTag := by
  intro e
  apply skip j hj
  rw [a.drawn_label,a.part_label (by omega),e]

theorem RowAt.tag_eq (a : RowAt l I H s c) {i : ℕ} (hi : i < H.rowEnd - c)
    (e : TopSeek.label s (TopSeek.current s) = TopSeek.label s (slot s i)) :
    H.partTag (c + i) = H.drawnTag := by
  rw [a.drawn_label,a.part_label hi] at e
  exact (ze32_inj e).symm

theorem RowAt.run_det_frame (a : RowAt l I H s c) :
    ∃ t k, Plain l s t k ∧ Traverse.SearchKeep s t ∧
      ((AtSeek l I H.advanced t ∧ k = 4 * (H.rowEnd - c) + 18 ∧
          ∀ j < H.rowEnd - c, H.partTag (c + j) ≠ H.drawnTag) ∨
       ∃ i < H.rowEnd - c, (∀ j < i, H.partTag (c + j) ≠ H.drawnTag) ∧ H.partTag (c + i) = H.drawnTag ∧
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
  refine ⟨t,k,pl,Traverse.SearchKeep.row hA.2 keep,?_⟩
  rcases out with ⟨skip,tpc,st,hk⟩ | ⟨i,hi,skip,leq,tpc,st,x17,x18,hk⟩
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
    exact ⟨⟨a.here.real.restate hA keep kp w0 w1,tpc,hA,x4⟩,hk,fun j hj => a.tag_ne le_rfl skip hj⟩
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
    refine ⟨i,hi,fun j hj => a.tag_ne (n := i) (by omega) skip hj,a.tag_eq hi leq,⟨⟨real,hA,x4⟩,tpc,a.deep,a.join,room,?_,?_,?_,?_⟩,hk⟩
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

theorem RowAt.run_det_head (a : RowAt l I H s c) :
    ∃ t k, Plain l s t k ∧ HeadFrame s t ∧
      ((AtSeek l I H.advanced t ∧ k = 4 * (H.rowEnd - c) + 18 ∧
          ∀ j < H.rowEnd - c, H.partTag (c + j) ≠ H.drawnTag) ∨
       ∃ i < H.rowEnd - c, (∀ j < i, H.partTag (c + j) ≠ H.drawnTag) ∧ H.partTag (c + i) = H.drawnTag ∧
         MatchAt l I (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)) t
           (H.hitLeft (c + i)) (H.hitRight (c + i)) ∧ k = 4 * i + 22) := by
  obtain ⟨t,k,pl,mem,out⟩ := a.run_det_frame
  exact ⟨t,k,pl,mem.1,out⟩

#print axioms RowAt.run_det_frame

theorem RowAt.run_det (a : RowAt l I H s c) :
    ∃ t k, Plain l s t k ∧
      ((AtSeek l I H.advanced t ∧ k = 4 * (H.rowEnd - c) + 18 ∧
          ∀ j < H.rowEnd - c, H.partTag (c + j) ≠ H.drawnTag) ∨
       ∃ i < H.rowEnd - c, (∀ j < i, H.partTag (c + j) ≠ H.drawnTag) ∧ H.partTag (c + i) = H.drawnTag ∧
         MatchAt l I (H.cursored ((recAddr l H.other (c + i + 1)).truncate 32)) t
           (H.hitLeft (c + i)) (H.hitRight (c + i)) ∧ k = 4 * i + 22) := by
  obtain ⟨t,k,pl,_,out⟩ := a.run_det_head
  exact ⟨t,k,pl,out⟩

#print axioms RowAt.run_det_head
#print axioms RowAt.run_det

end Row

/-- The first `i < n` with `p i`. -/
def firstHit (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => match firstHit p n with
    | some i => some i
    | none => if p n then some n else none

theorem firstHit_none (p : ℕ → Bool) (n : ℕ) : firstHit p n = none ↔ ∀ j < n, p j = false := by
  induction n with
  | zero => simp [firstHit]
  | succ n ih =>
    simp only [firstHit]
    cases e : firstHit p n with
    | some i =>
      simp only [reduceCtorEq,false_iff]
      intro hall
      have := (ih.not).1 (by rw [e]; simp)
      push Not at this
      obtain ⟨j,hj,pj⟩ := this
      exact pj (hall j (by omega))
    | none =>
      have hn := ih.1 e
      by_cases pn : p n = true
      · simp only [pn,if_true,reduceCtorEq,false_iff]
        intro hall; rw [hall n (by omega)] at pn; cases pn
      · simp only [pn,Bool.false_eq_true,if_false,true_iff]
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with lt | rfl
        · exact hn j lt
        · simpa using pn

theorem firstHit_some (p : ℕ → Bool) (n i : ℕ) :
    firstHit p n = some i ↔ i < n ∧ (∀ j < i, p j = false) ∧ p i = true := by
  induction n generalizing i with
  | zero => simp [firstHit]
  | succ n ih =>
    simp only [firstHit]
    cases e : firstHit p n with
    | some i' =>
      obtain ⟨lt,lo,pi⟩ := (ih (i := i')).1 e
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega,lo,pi⟩
      · rintro ⟨_,lo',pi'⟩
        rcases Nat.lt_trichotomy i' i with h | h | h
        · rw [lo' i' h] at pi; cases pi
        · exact h
        · rw [lo i h] at pi'; cases pi'
    | none =>
      have hn := (firstHit_none p n).1 e
      by_cases pn : p n = true
      · simp only [pn,if_true,Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by omega,hn,pn⟩
        · rintro ⟨hi,_,pi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | e'
          · rw [hn i lt] at pi; cases pi
          · exact e'.symm
      · simp only [pn,Bool.false_eq_true,if_false,reduceCtorEq,false_iff]
        rintro ⟨hi,_,pi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
        · rw [hn i lt] at pi; cases pi
        · exact pn pi

end Alias29.U2752.LogHeap.Logical
