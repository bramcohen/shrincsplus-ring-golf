import SignStoreFrame

/-! Low-strip insertion in the actual 2,752-byte signer. The aligned
branch skips the third store and the shifts by the complementary amount. -/

namespace Alias29.U2752.Signer.PackDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

def Keep (s t : MachineState) := ∀ r : Reg,
  r ∈ [.x1,.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x31] → t.getReg r = s.getReg r

variable {s t u : MachineState} {p w : Nat}

theorem Keep.trans (a : Keep s t) (b : Keep t u) : Keep s u :=
  fun r h => (b r h).trans (a r h)

def word (n : Nat) : Word := BitVec.ofNat 64 n

theorem nat_word (h : p < 2^64) : (word p).toNat = p := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem neg_shift (a : Word) (h : 0 < a.toNat % 64) :
    (0 - a).toNat % 64 = 64 - a.toNat % 64 := by
  rw [BitVec.toNat_sub, show (0 : Word).toNat = 0 from rfl, Nat.add_zero,
    Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2^64)]
  omega

namespace Insert

def setupCode : List (BitVec 32) :=
  [0x40620233, 0x03f27813, 0x00625893, 0x00389893, 0x01059933, 0x010619b3, 0x02080063]
def spillCode : List (BitVec 32) :=
  [0x41000a33, 0x0145dab3, 0x0159e9b3, 0x01465ab3, 0x0108bb03, 0x015b6b33, 0x0168b823]
def pairCode : List (BitVec 32) :=
  [0x0008bb03, 0x012b6b33, 0x0168b023, 0x0088bb03, 0x013b6b33, 0x0168b423]

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.reg .x4) (.reg .x6))
  let e1 : E := (.bin .and e0 (.c 63#64))
  ⟨⟨{ RegFile.init with r4 := e0, r16 := e1, r17 := (.bin .sll (.bin .srl e0 (.c 6#64)) (.c 3#64)), r18 := (.bin .sll (.reg .x11) e1), r19 := (.bin .sll (.reg .x12) e1) }, [], []⟩, (.ite .eq e1 (.c 0#64) (.c 0x6980#64) (.c 0x6964#64)), .branch, 7, 7⟩
theorem setup : (symRun {} setupCode 0x6948#64 7) = some setup.res := by rfl
abbrev spill.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.c 0#64) (.reg .x16))
  let e1 : E := (.bin .srl (.reg .x12) e0)
  let e2 : E := (.bin .add (.reg .x17) (.c 16#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .or e3 e1)
  ⟨⟨{ RegFile.init with r19 := (.bin .or (.reg .x19) (.bin .srl (.reg .x11) e0)), r20 := e0, r21 := e1, r22 := e4 }, [(⟨(some (.reg .x17)), 16#64⟩, e4)], [.valid ⟨(some (.reg .x17)), 16#64⟩ 8]⟩, (.c 0x6980#64), .fuel, 7, 7⟩
theorem spill : (symRun {} spillCode 0x6964#64 7) = some spill.res := by rfl
abbrev pair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x17) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .or e1 (.reg .x19))
  ⟨⟨{ RegFile.init with r22 := e2 }, [(⟨(some (.reg .x17)), 8#64⟩, e2), (⟨(some (.reg .x17)), 0#64⟩, (.bin .or (.ld (.reg .x17)) (.reg .x18)))], [.valid ⟨(some (.reg .x17)), 8#64⟩ 8, .valid ⟨(some (.reg .x17)), 0#64⟩ 8]⟩, (.c 0x6998#64), .fuel, 6, 6⟩
theorem pair : (symRun {} pairCode 0x6980#64 6) = some pair.res := by rfl

private theorem code_at : CodeAt image 0x6948 (setupCode ++ spillCode ++ pairCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def dst (p : Nat) := word (8*(p/64))

def cost (p : Nat) := if p%64 = 0 then 13 else 20

/-- Words to OR into memory. In the aligned case both right-shifted
pieces are mathematically zero. -/
def patch (p : Nat) (x y : Word) (a : Word) : Word :=
  if a = dst p + 8 then (y <<< (p%64)) ||| (x >>> (64-p%64))
  else if a = dst p then x <<< (p%64)
  else if a = dst p + 16 then y >>> (64-p%64)
  else 0

structure Post (s t : MachineState) (p : Nat) : Prop where
  pc : t.pc = 0x6998
  regs : Keep s t
  fields : t.getReg .x3 = s.getReg .x3
  cursor : t.getReg .x4 = word p
  high : t.getReg .x14 = s.getReg .x14
  mem : ∀ a, t.getMem a = s.getMem a ||| patch p (s.getReg .x11) (s.getReg .x12) a

theorem dst_nat (hp : p ≤ 21032) : (dst p).toNat = 8*(p/64) := nat_word (by omega)

theorem dst_valid (hp : p ≤ 21032) :
    accessValid (dst p) 8 = true ∧ accessValid (dst p + 8) 8 = true ∧
    accessValid (dst p + 16) 8 = true := by
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES,
    BitVec.toNat_add, dst_nat hp, show (8 : Word).toNat = 8 from rfl, show (16 : Word).toNat = 16 from rfl]
  omega

theorem patch_zero (lo : 640 ≤ p) (hi : p ≤ 21032) (x y a : Word)
    (out : a.toNat < 80 ∨ 2832 ≤ a.toNat) : patch p x y a = 0 := by
  have d := dst_nat hi
  have e8 : (dst p + 8).toNat = 8*(p/64)+8 := by
    rw [BitVec.toNat_add, d, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have e16 : (dst p + 16).toNat = 8*(p/64)+16 := by
    rw [BitVec.toNat_add, d, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold patch
  split_ifs with h h h
  · rw [h, e8] at out; omega
  · rw [h, d] at out; omega
  · rw [h, e16] at out; omega
  · rfl

private structure Started (s t : MachineState) (p : Nat) : Prop where
  pc : t.pc = if p%64 = 0 then 0x6980 else 0x6964
  regs : Keep s t
  fields : t.getReg .x3 = s.getReg .x3
  cursor : t.getReg .x4 = word p
  high : t.getReg .x14 = s.getReg .x14
  lo : t.getReg .x11 = s.getReg .x11
  hi : t.getReg .x12 = s.getReg .x12
  off : (t.getReg .x16).toNat = p%64
  ptr : t.getReg .x17 = dst p
  first : t.getReg .x18 = s.getReg .x11 <<< (p%64)
  second : t.getReg .x19 = s.getReg .x12 <<< (p%64)
  mem : ∀ a, t.getMem a = s.getMem a

private theorem beginRun (pc : s.pc = 0x6948)
    (endBit : (s.getReg .x4).toNat = p + (s.getReg .x6).toNat) (hi : p ≤ 21032) :
    ∃ t, Steps image s 7 7 t ∧ Started s t p := by
  have code : CodeAt image 0x6948 setupCode := CodeAt.sub code_at 0 7 (by decide)
  let x := s.getReg .x4 - s.getReg .x6
  have sub : x.toNat = p := by
    unfold x
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have off : (x &&& 63).toNat = p%64 := by
    rw [BitVec.toNat_and, sub]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have amt : (x &&& 63).toNat % 64 = p%64 := by rw [off, Nat.mod_mod]
  refine ⟨_, symRun_sound setup code s pc True.intro,
    ⟨?_, ?_, rfl, ?_, rfl, rfl, rfl, off, ?_, ?_, ?_, fun _ => rfl⟩⟩
  · simp only [Result.toState_pc, setup.res, E.eval, BinOp.eval, CmpOp.eval]
    change (if (x &&& 63) == 0 then (0x6980 : Word) else 0x6964) = _
    simp only [beq_iff_eq, BitVec.toNat_eq, off, show (0 : Word).toNat = 0 from rfl]
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · exact BitVec.eq_of_toNat_eq (sub.trans (nat_word (by omega)).symm)
  · change x >>> (6 : Nat) <<< (3 : Nat) = dst p
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, sub, dst_nat hi, Nat.mod_eq_of_lt (by omega)]
    omega
  · change s.getReg .x11 <<< ((x &&& 63).toNat % 64) = _
    rw [amt]
  · change s.getReg .x12 <<< ((x &&& 63).toNat % 64) = _
    rw [amt]

private structure Ready (s t : MachineState) (p : Nat) : Prop where
  pc : t.pc = 0x6980
  regs : Keep s t
  fields : t.getReg .x3 = s.getReg .x3
  cursor : t.getReg .x4 = word p
  high : t.getReg .x14 = s.getReg .x14
  ptr : t.getReg .x17 = dst p
  first : t.getReg .x18 = s.getReg .x11 <<< (p%64)
  second : t.getReg .x19 = (s.getReg .x12 <<< (p%64)) ||| (s.getReg .x11 >>> (64-p%64))
  mem : ∀ a, t.getMem a =
    if a = dst p+16 then s.getMem a ||| (s.getReg .x12 >>> (64-p%64)) else s.getMem a

private theorem carry (a : Started s t p) (hi : p ≤ 21032) :
    ∃ u, Steps image t (if p%64 = 0 then 0 else 7) (if p%64 = 0 then 0 else 7) u ∧
      Ready s u p := by
  by_cases aligned : p%64 = 0
  · rw [if_pos aligned]
    refine ⟨_, .refl _, ⟨a.pc.trans (if_pos aligned), a.regs, a.fields, a.cursor, a.high,
      a.ptr, a.first, ?_, ?_⟩⟩
    · rw [a.second, BitVec.ushiftRight_eq_zero (by omega : 64 ≤ 64-p%64), BitVec.or_zero]
    · intro q
      rw [a.mem, BitVec.ushiftRight_eq_zero (by omega : 64 ≤ 64-p%64), BitVec.or_zero, ite_self]
  rw [if_neg aligned]
  have code : CodeAt image 0x6964 spillCode := CodeAt.sub code_at 7 7 (by decide)
  have valid : spill.res.obligs t := by
    change accessValid (t.getReg .x17 + 16) 8 = true
    rw [a.ptr]
    exact (dst_valid hi).2.2
  have amt : (0 - t.getReg .x16).toNat % 64 = 64-p%64 := by
    rw [neg_shift _ (by rw [a.off]; omega), a.off, Nat.mod_mod]
  refine ⟨_, symRun_sound spill code t (a.pc.trans (if_neg aligned)) valid,
    ⟨rfl, a.regs.trans ?_, a.fields, a.cursor, a.high, a.ptr, a.first, ?_, ?_⟩⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · change t.getReg .x19 ||| (t.getReg .x11 >>> ((0 - t.getReg .x16).toNat % 64)) = _
    rw [a.second, a.lo, amt]
  · intro q
    change (if q = t.getReg .x17 + 16 then
      t.getMem (t.getReg .x17 + 16) ||| (t.getReg .x12 >>> ((0-t.getReg .x16).toNat % 64))
      else t.getMem q) = _
    rw [a.ptr, a.hi, amt, a.mem, a.mem]
    split
    · subst q; rfl
    · rfl

private theorem doneRun (a : Ready s t p) (hi : p ≤ 21032) :
    ∃ u, Steps image t 6 6 u ∧ Post s u p := by
  have code : CodeAt image 0x6980 pairCode := CodeAt.sub code_at 14 6 (by decide)
  have valid : pair.res.obligs t := by
    simp only [Result.obligs, pair.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a.ptr,
      BitVec.add_zero]
    exact ⟨(dst_valid hi).2.1, (dst_valid hi).1⟩
  refine ⟨_, symRun_sound pair code t a.pc valid, ⟨rfl,a.regs.trans ?_,a.fields,a.cursor,a.high,?_⟩⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro q
    have d8 : dst p + 8 ≠ dst p + 16 := by rw [ne_eq, BitVec.add_right_inj]; decide
    have d0 : dst p ≠ dst p + 16 := by
      have h : dst p + 0 ≠ dst p + 16 := by rw [ne_eq, BitVec.add_right_inj]; decide
      simpa only [show dst p + 0 = dst p from BitVec.add_zero _] using h
    simp only [Result.toState_getMem, pair.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    change (if q = t.getReg .x17+8 then t.getMem (t.getReg .x17+8) ||| t.getReg .x19
      else if q = t.getReg .x17 then t.getMem (t.getReg .x17) ||| t.getReg .x18 else t.getMem q) = _
    simp only [a.ptr, a.mem, if_neg d8, if_neg d0, a.second, a.first, patch]
    split_ifs <;> first | rfl | (subst q; rfl) | exact BitVec.or_zero.symm

theorem run (pc : s.pc = 0x6948)
    (endBit : (s.getReg .x4).toNat = p + (s.getReg .x6).toNat) (hi : p ≤ 21032) :
    ∃ t, Steps image s (cost p) (cost p) t ∧ Post s t p := by
  obtain ⟨t,r,a⟩ := beginRun pc endBit hi
  obtain ⟨u,q,b⟩ := carry a hi
  obtain ⟨v,f,c⟩ := doneRun b hi
  exact ⟨_, ((r.trans q).trans f).of_eq (by unfold cost; split <;> rfl)
    (by unfold cost; split <;> rfl), c⟩

#print axioms run
end Insert
end Alias29.U2752.Signer.PackDigit
