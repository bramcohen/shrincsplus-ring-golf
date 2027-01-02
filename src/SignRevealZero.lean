import SymIrAbbrev2752
import SignReveal

/-! The 21-chain reveal following the owner opening and the call to
the packer, checked against the 2,752-byte signer. -/

namespace Alias29.U2752.Signer.Scan.Reveal.Zero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1600000

def setupCode : List (BitVec 32) :=
  [0x000421b7, 0x00070237, 0x48020213, 0x008002b7, 0x01500313, 0x01800393]
def callCode : List (BitVec 32) := [0x03013503, 0xd75fe0ef]

-- The 16 words of the layer-2 loop occur here again at a different PC.
abbrev setup.res : Result :=
  ⟨⟨{ RegFile.init with r3 := (eC 0x42000), r4 := (eC 0x70480), r5 := (eC 0x800000), r6 := (eC 21), r7 := (eC 24) }, [], []⟩, (eC 0x7464), .fuel, 6, 6⟩
theorem setup : (symRun {} setupCode 0x744c#64 6) = some setup.res := by rfl
abbrev body.res : Result :=
  let e0 := (bA (eR .x6) (eC 0xffffffffffffffff))
  let e1 := (.ld (eR .x3))
  let e2 := (bS (eC 53) e1)
  let e3 := (bM e2 (eR .x7))
  let e4 := (bA e3 (eR .x5))
  let e5 := (bA e4 (eC 16))
  let e6 := (.ld e5)
  ⟨⟨{ RegFile.init with r3 := (bA (eR .x3) (eC 8)), r4 := (bA (eR .x4) (eC 24)), r5 := (bA (eR .x5) (eC 0x510)), r6 := e0, r8 := e4, r9 := e6 }, [((mA .x4 16), e6), ((mA .x4 8), (.ld (bA e4 (eC 8)))), ((mA .x4 0), (.ld e4))], [.valid (mA .x4 16) 8, .ne ⟨(some e4), 16#64⟩ (mA .x4 0), .ne ⟨(some e4), 16#64⟩ (mA .x4 8), .valid ⟨(some e4), 16#64⟩ 8, .valid (mA .x4 8) 8, .ne ⟨(some e4), 8#64⟩ (mA .x4 0), .valid ⟨(some e4), 8#64⟩ 8, .valid (mA .x4 0) 8, .valid ⟨(some e4), 0#64⟩ 8, .valid (mA .x3 0) 8]⟩, (.ite .ne e0 (eC 0) (eC 0x7464) (eC 0x74a4)), .branch, 16, 19⟩
theorem body : (symRun { noAlias := true } loop2Code 0x7464#64 16) = some body.res := by rfl
abbrev packCall.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x74ac), r10 := (.ld (bA (eR .x2) (eC 48))) }, [], [.valid (mA .x2 48) 8]⟩, (eC 0x621c), .jump, 2, 2⟩
theorem packCall : (symRun {} callCode 0x74a4#64 2) = some packCall.res := by rfl

private theorem code_at : CodeAt image 0x744c (setupCode ++ loop2Code ++ callCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {entry s t : MachineState} {i : Nat}

def mark (s : MachineState) (i : Nat) :=
  atN (0x800000 + 24*(54*i + (53 - (digit s i).toNat)))

structure Cursor (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < 21 then 0x7464 else 0x74a4
  base : s.getReg .x2 = 0x18d0
  dig : s.getReg .x3 = atN (0x42000 + 8*i)
  out : s.getReg .x4 = atN (0x70480 + 24*i)
  bank : s.getReg .x5 = atN (0x800000 + 1296*i)
  left : s.getReg .x6 = atN (21 - i)
  size : s.getReg .x7 = 24

private def ptr (s : MachineState) :=
  (53 - s.getMem (s.getReg .x3)) * s.getReg .x7 + s.getReg .x5

private theorem selected (cur : Cursor i s) (hi : i < 21)
    (mem : Frame entry s 0x70480 (0x70480+24*i)) (bound : (digit entry i).toNat < 54) :
    ptr s = mark entry i ∧ lowerValue s (ptr s) = lowerValue entry (mark entry i) := by
  have eq : s.getMem (s.getReg .x3) = digit entry i := by
    rw [cur.dig]
    refine mem _ (.inl ?_)
    rw [atN_nat (by omega)]
    omega
  have sub : 53 - digit entry i = atN (53-(digit entry i).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le, show (53 : Word).toNat = 53 from rfl, atN_nat (by omega)]
    rw [BitVec.le_def, show (53 : Word).toNat = 53 from rfl]
    omega
  have e : ptr s = mark entry i := by
    rw [ptr, eq, cur.size, cur.bank, sub, show (24 : Word) = atN 24 from rfl, mark,
      atN, atN, atN, atN, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [e]
  refine ⟨rfl, ?_⟩
  unfold lowerValue
  rw [mem _ (.inr ?_), mem _ (.inr ?_), mem _ (.inr ?_)]
  · rw [mark, show (16 : Word) = atN 16 from rfl, plus, atN_nat (by omega)]
    omega
  · rw [mark, show (8 : Word) = atN 8 from rfl, plus, atN_nat (by omega)]
    omega
  · rw [mark, atN_nat (by omega)]
    omega

private theorem checked (cur : Cursor i s) (hi : i < 21)
    (sel : ptr s = mark entry i) : body.res.obligs s := by
  simp only [Result.obligs, body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
    BitVec.add_zero]
  change accessValid (s.getReg .x4 + 16) 8 = true ∧ ptr s + 16 ≠ s.getReg .x4 ∧
    ptr s + 16 ≠ s.getReg .x4 + 8 ∧ accessValid (ptr s + 16) 8 = true ∧
    accessValid (s.getReg .x4 + 8) 8 = true ∧ ptr s + 8 ≠ s.getReg .x4 ∧
    accessValid (ptr s + 8) 8 = true ∧ accessValid (s.getReg .x4) 8 = true ∧
    accessValid (ptr s) 8 = true ∧ accessValid (s.getReg .x3) 8 = true
  have add8 (x : Nat) : atN x + 8 = atN (x+8) := plus x 8
  have add16 (x : Nat) : atN x + 16 = atN (x+16) := plus x 16
  simp only [sel, mark, cur.out, cur.dig, add8, add16]
  refine ⟨valid8 (by omega) (by omega), ?_, ?_, valid8 (by omega) (by omega),
    valid8 (by omega) (by omega), ?_, valid8 (by omega) (by omega),
    valid8 (by omega) (by omega), valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩
  all_goals rw [ne_eq, BitVec.toNat_eq, atN_nat (by omega), atN_nat (by omega)]; omega

private theorem step (hi : i < 21) (cur : Cursor i s) (mem : Frame entry s 0x70480 (0x70480+24*i))
    (bound : (digit entry i).toNat < 54) :
    ∃ t, Steps image s 16 19 t ∧ Cursor (i+1) t ∧ Frame s t (0x70480+24*i) (0x70480+24*i+24) ∧
      Written t (0x70480+24*i) (lowerValue entry (mark entry i)) := by
  have code : CodeAt image 0x7464 loop2Code := CodeAt.sub code_at 6 16 (by decide)
  obtain ⟨sel, val⟩ := selected cur hi mem bound
  have run := symRun_sound body code s (cur.pc.trans (if_pos hi)) (checked cur hi sel)
  have write (a : Word) : (body.res.toState s).getMem a =
      if a = atN (0x70480+24*i) + 16 then s.getMem (ptr s + 16)
      else if a = atN (0x70480+24*i) + 8 then s.getMem (ptr s + 8)
      else if a = atN (0x70480+24*i) then s.getMem (ptr s) else s.getMem a := by
    simp only [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, cur.out]
    rfl
  refine ⟨_, run, ⟨?_, cur.base, ?_, ?_, ?_, ?_, cur.size⟩, ?_⟩
  · simp only [Result.toState_pc, body.res, E.eval, CmpOp.eval, BinOp.eval]
    exact (congrArg (fun x : Word => if x + 18446744073709551615 != 0 then (0x7464 : Word)
      else 0x74a4) cur.left).trans (branch _ _ hi (by decide))
  · change s.getReg .x3 + atN 8 = _
    rw [cur.dig, plus, Nat.mul_succ, Nat.add_assoc]
  · change s.getReg .x4 + atN 24 = _
    rw [cur.out, plus, Nat.mul_succ, Nat.add_assoc]
  · change s.getReg .x5 + atN 1296 = _
    rw [cur.bank, plus, Nat.mul_succ, Nat.add_assoc]
  · change s.getReg .x6 + 18446744073709551615 = _
    rw [cur.left, counter hi (by decide)]
  · rw [← val]
    obtain ⟨h8,h16,h816⟩ := distinct (atN (0x70480+24*i))
    apply copied (by omega)
    · intro a h h' h''
      rw [write, if_neg h'', if_neg h', if_neg h]
    · simp only [write, if_neg h8, if_neg h16, if_neg h816, ↓reduceIte, lowerValue, and_self]

theorem run (pc : entry.pc = 0x744c) (base : entry.getReg .x2 = 0x18d0)
    (digits : ∀ i, i < 21 → (digit entry i).toNat < 54) :
    ∃ t, Steps image entry 344 407 t ∧ t.pc = 0x621c ∧ t.getReg .x1 = 0x74ac ∧
      t.getReg .x2 = 0x18d0 ∧ t.getReg .x10 = entry.getMem 0x1900 ∧ Frame entry t 0x70480 0x70678 ∧
      ∀ i, i < 21 → Written t (0x70480+24*i) (lowerValue entry (mark entry i)) := by
  have first : CodeAt image 0x744c setupCode := CodeAt.sub code_at 0 6 (by decide)
  have last : CodeAt image 0x74a4 callCode := CodeAt.sub code_at 22 2 (by decide)
  have r := symRun_sound setup first entry pc True.intro
  have cur : Cursor 0 (setup.res.toState entry) := ⟨rfl, base, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨u,q,finish,frame,out⟩ :=
    walk (cur := Cursor) (value := fun i => lowerValue entry (mark entry i))
      (lo := 0x70480) (n := 21) (k := 16) (c := 19) (entry := entry)
      (by decide) (fun i _ h a b => step h a b (digits i h))
      21 (Nat.zero_add _) cur (fun _ _ => rfl)
  have ok : packCall.res.obligs u := by
    change accessValid (u.getReg .x2 + 48) 8 = true
    rw [finish.base]
    decide
  have call := symRun_sound packCall last u (finish.pc.trans (if_neg (by decide))) ok
  refine ⟨_, (r.trans q).trans call, rfl, rfl, finish.base, ?_, fun p h => frame p h,
    fun i h => out i (Nat.zero_le _) h⟩
  change u.getMem (u.getReg .x2 + 48) = _
  rw [finish.base]
  exact frame _ (.inl (by decide))

#print axioms run
end Alias29.U2752.Signer.Scan.Reveal.Zero
