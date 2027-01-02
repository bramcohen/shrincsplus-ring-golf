import SignOpeningCode

/-! Owner opening through the call to the packer. Every selected
link, record, nonce and digit below is read from the entry memory. -/

namespace Alias29.U2752.Signer.Scan.Reveal.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 900000

def half (s : MachineState) := Row.half.chosen s (s.getReg .x17)
def quarter (s : MachineState) := Row.quarter.chosen s (half s)

/-- Each selector chooses one of two link slots. Both pointers must be in
bounds, but their values may coincide. Marks and the nonce are arbitrary. -/
structure Ready (s : MachineState) : Prop where
  base : s.getReg .x2 = 0x18d0
  tip : Node (s.getReg .x17)
  selector : ∀ r : Row, r.bit s
  selectedHalf : Node (half s)
  adjacentHalf : Node (Row.half.sibling s (s.getReg .x17))
  selectedQuarter : Node (quarter s)
  adjacentQuarter : Node (Row.quarter.sibling s (half s))
  digits : ∀ i, i < 21 → (digit s i).toNat < 54

structure PackedInput (s t : MachineState) : Prop where
  pc : t.pc = 0x621c
  ra : t.getReg .x1 = 0x74ac
  base : t.getReg .x2 = 0x18d0
  profile : t.getReg .x10 = s.getMem 0x1900
  siblingH : Written t 0x70030 (record s (Row.half.sibling s (s.getReg .x17)))
  siblingQ : Written t 0x70048 (record s (Row.quarter.sibling s (half s)))
  nonce : t.getMem 0x70cf0 = (s.getWord32 (quarter s+48)).zeroExtend 64
  marks : ∀ i, i < 21 → Written t (0x70480+24*i) (lowerValue s (Zero.mark s i))
  frame : ∀ p : Word, (p.toNat < 0x70030 ∨ 0x70060 ≤ p.toNat) →
    (p.toNat < 0x70480 ∨ 0x70678 ≤ p.toNat) → p ≠ 0x70cf0 → t.getMem p = s.getMem p

variable {entry s t : MachineState} {p : Word} {r : Row}

/-- The precise frame also gives the common retry and history frame. -/
theorem PackedInput.keeps (out : PackedInput entry t) : Frame entry t 0x70030 0x70cf8 := by
  intro p h
  refine out.frame p (by omega) (by omega) ?_
  rintro rfl
  exact absurd h (by decide)

private theorem record_same (mem : Frame entry s 0x70030 r.dest) (valid : Node p) :
    record s p = record entry p := by
  have limit : r.dest ≤ 0x70048 := by cases r <;> decide
  have lo := valid.min
  have hi := valid.max
  have e (k : Word) (hk : k.toNat ≤ 40) : s.getMem (p+k) = entry.getMem (p+k) := by
    apply mem
    right
    rw [BitVec.toNat_add]
    omega
  rw [record, e 24 (by decide), e 32 (by decide), e 40 (by decide)]
  rfl

/-- Read the selector and both links through writes to earlier fields. -/
private theorem openRow (pc : s.pc = r.pc) (base : s.getReg .x2 = 0x18d0)
    (tip : s.getReg .x17 = p) (mem : Frame entry s 0x70030 r.dest)
    (b : r.bit entry) (valid : Node p) (adj : Node (r.sibling entry p)) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = r.next ∧ t.getReg .x2 = 0x18d0 ∧
      t.getReg .x17 = r.chosen entry p ∧ Frame s t r.dest (r.dest+24) ∧
      Frame entry t 0x70030 (r.dest+24) ∧ Written t r.dest (record entry (r.sibling entry p)) := by
  have byte : s.getByte r.slot = entry.getByte r.slot := by
    unfold MachineState.getByte
    rw [mem _ (.inl (by cases r <;> decide))]
  have bit : r.bit s := by rw [Row.bit, byte]; exact b
  have same (side : Bool) : r.child s p side = r.child entry p side := by
    have limit : r.dest ≤ 0x70048 := by cases r <;> decide
    unfold Row.child MachineState.getWord32
    rw [mem _ (.inr (le_trans limit (le_trans (by decide) (valid.link r side).2)))]
  have right : r.sibling s p = r.sibling entry p := by
    unfold Row.sibling Row.side
    rw [byte, same]
  have left : r.chosen s p = r.chosen entry p := by
    unfold Row.chosen Row.side
    rw [byte, same]
  obtain ⟨t, steps, next, bt, selected, frame, out⟩ :=
    row pc base tip bit valid (by rw [right]; exact adj)
  rw [right, record_same mem adj] at out
  exact ⟨t, steps, next, bt, selected.trans left, frame,
    mem.join frame (by cases r <;> decide) (by omega), out⟩

private theorem beforeReveal (pc : entry.pc = 0x73b4) (ptr : entry.getReg .x22 = 0x70d80)
    (h : Ready entry) :
    ∃ t, Steps image entry 37 37 t ∧ t.pc = 0x744c ∧ t.getReg .x2 = 0x18d0 ∧
      Written t 0x70030 (record entry (Row.half.sibling entry (entry.getReg .x17))) ∧
      Written t 0x70048 (record entry (Row.quarter.sibling entry (half entry))) ∧
      t.getMem 0x70cf0 = (entry.getWord32 (quarter entry+48)).zeroExtend 64 ∧
      ∀ p : Word, (p.toNat < 0x70030 ∨ 0x70060 ≤ p.toNat) → p ≠ 0x70cf0 →
        t.getMem p = entry.getMem p := by
  obtain ⟨u,a,branch,bu,cu,mu⟩ := enter pc
  obtain ⟨v,b,second,bv,cv,_,mv,hv⟩ := openRow (entry := entry) (r := .half)
    (s := u) (branch.trans (if_pos ptr)) (bu.trans h.base) cu (fun z _ => mu z)
    (h.selector _) h.tip h.adjacentHalf
  obtain ⟨w,c,last,bw,cw,f,mw,hw⟩ := openRow (entry := entry) (r := .quarter)
    (p := half entry) second bv cv mv (h.selector _) h.selectedHalf h.adjacentQuarter
  obtain ⟨t,d,donePC,bt,nt,mt⟩ := nonce (p := quarter entry) last bw cw h.selectedQuarter
  have eq : w.getWord32 (quarter entry+48) = entry.getWord32 (quarter entry+48) := by
    have hh := (h.selectedQuarter.link .quarter false).2
    change 0x80000 ≤ (alignToDword (quarter entry + 0 + 48)).toNat at hh
    rw [show quarter entry + 0 = quarter entry from BitVec.add_zero _] at hh
    unfold MachineState.getWord32
    rw [mw _ (.inr (le_trans (by decide) hh))]
  rw [eq] at nt
  refine ⟨t, ((a.trans b).trans c).trans d, donePC, bt, ?_, ?_, nt,
    fun z hz ne => (mt _ ne).trans (mw _ hz)⟩
  · unfold Written
    rw [mt _ (by decide), mt _ (by decide), mt _ (by decide),
      f _ (.inl (by decide)), f _ (.inl (by decide)), f _ (.inl (by decide))]
    exact hv
  · unfold Written
    rw [mt _ (by decide), mt _ (by decide), mt _ (by decide)]
    exact hw

theorem run (pc : entry.pc = 0x73b4) (ptr : entry.getReg .x22 = 0x70d80) (h : Ready entry) :
    ∃ t, Steps image entry 381 444 t ∧ PackedInput entry t := by
  obtain ⟨u,a,start,bu,hs,qs,n,mem⟩ := beforeReveal pc ptr h
  have dg (i : Nat) (hi : i < 21) : digit u i = digit entry i := by
    apply mem
    · left
      rw [atN_nat (by omega)]
      omega
    · rw [ne_eq, BitVec.toNat_eq, atN_nat (by omega), show (0x70cf0 : Word).toNat = 0x70cf0 from rfl]
      omega
  obtain ⟨t,b,donePC,ra,bt,profile,frame,marks⟩ :=
    Zero.run start bu (fun i hi => by rw [dg i hi]; exact h.digits i hi)
  refine ⟨t, a.trans b, ⟨donePC,ra,bt,
    profile.trans (mem _ (.inl (by decide)) (by decide)), ?_, ?_,
    (frame _ (.inr (by decide))).trans n, ?_, fun z l r ne => (frame _ r).trans (mem z l ne)⟩⟩
  · unfold Written
    rw [frame _ (.inl (by decide)), frame _ (.inl (by decide)), frame _ (.inl (by decide))]
    exact hs
  · unfold Written
    rw [frame _ (.inl (by decide)), frame _ (.inl (by decide)), frame _ (.inl (by decide))]
    exact qs
  · intro i hi
    have m : Zero.mark u i = Zero.mark entry i := by rw [Zero.mark, dg i hi]; rfl
    have same (x : Word) (hx : x.toNat ≤ 16) :
        u.getMem (Zero.mark entry i + x) = entry.getMem (Zero.mark entry i + x) := by
      have low : 0x800000 ≤ (Zero.mark entry i + x).toNat := by
        rw [Zero.mark, BitVec.toNat_add, atN_nat (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      refine mem _ (.inr (by omega)) ?_
      intro e
      rw [e] at low
      exact absurd low (by decide)
    have first : u.getMem (Zero.mark entry i) = entry.getMem (Zero.mark entry i) := by
      simpa only [show Zero.mark entry i + 0 = Zero.mark entry i from BitVec.add_zero _] using
        same 0 (by decide)
    have out := marks i hi
    rw [m, lowerValue, first, same 8 (by decide), same 16 (by decide)] at out
    exact out

end Alias29.U2752.Signer.Scan.Reveal.Opening
