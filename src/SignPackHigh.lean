import SignHistoryBitmapUpdate
import SignGateBranch
import ReadBufferExt

/-! The final high-byte copy in generators/pack_image_2752.py.
The destination begins five bytes into a word, so correctness is stated
on bytes, including every byte outside the 203-byte destination. -/
namespace Alias29.U2752.Signer.PackTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20500
set_option maxHeartbeats 2000000

def setupCode : List (BitVec 32) := [0x0cb28593, 0x00001637, 0xa4560613]
def byteCode : List (BitVec 32) := [0x0002c683, 0x00d60023]
def nextCode : List (BitVec 32) := [0x00128293, 0x00160613, 0xfeb298e3]
def okCode : List (BitVec 32) := [0x00100513, 0x00008067]
def failCode : List (BitVec 32) := [0x00000513, 0x00008067]

private theorem code_at :
    CodeAt image 0x68b4 (setupCode ++ byteCode ++ nextCode ++ okCode ++ failCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem setup_at : CodeAt image 0x68b4 setupCode := CodeAt.sub code_at 0 3 (by decide)
theorem byte_at : CodeAt image 0x68c0 byteCode := CodeAt.sub code_at 3 2 (by decide)
theorem next_at : CodeAt image 0x68c8 nextCode := CodeAt.sub code_at 5 3 (by decide)
theorem ok_at : CodeAt image 0x68d4 okCode := CodeAt.sub code_at 8 2 (by decide)
theorem fail_at : CodeAt image 0x68dc failCode := CodeAt.sub code_at 10 2 (by decide)

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r11 := (.bin .add (.reg .x5) (.c 203#64)), r12 := (.c 0xa45#64) }, [], []⟩, (.c 0x68c0#64), .fuel, 3, 3⟩
theorem setup : (symRun {} setupCode 0x68b4 3) = some setup.res := by rfl
abbrev advance.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r12 := (.bin .add (.reg .x12) (.c 1#64)) }, [], []⟩, (.ite .ne e0 (.reg .x11) (.c 0x68c0#64) (.c 0x68d4#64)), .branch, 3, 3⟩
theorem advance : (symRun {} nextCode 0x68c8 3) = some advance.res := by rfl
abbrev good.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 1#64) }, [], []⟩, (.bin .and (.reg .x1) (.c 0xfffffffffffffffe#64)), .jump, 2, 2⟩
theorem good : (symRun {} okCode 0x68d4 2) = some good.res := by rfl
abbrev bad.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 0#64) }, [], []⟩, (.bin .and (.reg .x1) (.c 0xfffffffffffffffe#64)), .jump, 2, 2⟩
theorem bad : (symRun {} failCode 0x68dc 2) = some bad.res := by rfl

def src (i : Nat) := BitVec.ofNat 64 (0x72000+i)
def dst (i : Nat) := BitVec.ofNat 64 (2629+i)

structure Cursor (s : MachineState) (i : Nat) : Prop where
  pc : s.pc = if i < 203 then 0x68c0 else 0x68d4
  fromPtr : s.getReg .x5 = src i
  toPtr : s.getReg .x12 = dst i
  last : s.getReg .x11 = src 203

variable {s t : MachineState} {i j : Nat}

theorem src_nat (hi : i ≤ 203) : (src i).toNat = 0x72000+i := by
  rw [src, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem dst_nat (hi : i ≤ 203) : (dst i).toNat = 2629+i := by
  rw [dst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private def loaded (s : MachineState) (i : Nat) :=
  (s.setReg .x13 ((s.getByte (src i)).zeroExtend 64)).setPC 0x68c4

private def stored (s : MachineState) (i : Nat) :=
  ((loaded s i).setByte (dst i) (s.getByte (src i))).setPC 0x68c8

private theorem one (cur : Cursor s i) (hi : i < 203) :
    Steps image s 2 2 (stored s i) := by
  have read : accessValid (src i) 1 = true := by
    simp [accessValid, rangeValid, MEMORY_BYTES, src_nat (by omega : i ≤ 203)]
    omega
  have write : accessValid (dst i) 1 = true := by
    simp [accessValid, rangeValid, MEMORY_BYTES, dst_nat (by omega : i ≤ 203)]
    omega
  have pc := cur.pc.trans (if_pos hi)
  have load : fetch image s = some (.base (.LBU .x13 .x5 0)) :=
    (CodeAt.fetch_at byte_at 0 _ rfl s pc).trans rfl
  have store : fetch image (loaded s i) = some (.base (.SB .x12 .x13 0)) :=
    (CodeAt.fetch_at byte_at 1 _ rfl _ rfl).trans rfl
  have ld : ordinaryStep s (.base (.LBU .x13 .x5 0)) = some (loaded s i) := by
    rw [classify_sound (m := .load .bu .x13 .x5 0#64) rfl, Micro.exec, BitVec.add_zero,
      cur.fromPtr, LoadKind.width, if_pos read, pc]
    rfl
  have cut (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
    apply BitVec.eq_of_toNat_eq
    simp
  have sb : ordinaryStep (loaded s i) (.base (.SB .x12 .x13 0)) = some (stored s i) := by
    rw [classify_sound (m := .store .b .x12 .x13 0#64) rfl, Micro.exec, BitVec.add_zero,
      show (loaded s i).getReg .x12 = dst i from cur.toPtr, StoreKind.width, if_pos write]
    change some (((loaded s i).setByte (dst i)
      (((s.getByte (src i)).zeroExtend 64).truncate 8)).setPC 0x68c8) = _
    rw [cut]
    rfl
  exact .step load ld (.step store sb (.refl _))

private theorem step (cur : Cursor s i) (hi : i < 203) :
    ∃ t, Steps image s 5 5 t ∧ Cursor t (i+1) ∧
      RegsPreserved [.x5,.x12,.x13] s t ∧
      ∀ p, t.getByte p = if p = dst i then s.getByte (src i) else s.getByte p := by
  let u := stored s i
  have run := symRun_sound advance next_at u rfl True.intro
  have x : u.getReg .x5 + 1 = src (i+1) := by
    rw [show u.getReg .x5 = src i from cur.fromPtr, src, src, ← Nat.add_assoc, BitVec.ofNat_add _ 1]
    rfl
  have y : u.getReg .x12 + 1 = dst (i+1) := by
    rw [show u.getReg .x12 = dst i from cur.toPtr, dst, dst, ← Nat.add_assoc, BitVec.ofNat_add _ 1]
    rfl
  refine ⟨_, (one cur hi).trans run, ⟨?_,x,y,cur.last⟩, ?_, ?_⟩
  · change (if u.getReg .x5 + 1 != u.getReg .x11 then 0x68c0 else 0x68d4) = _
    have test : (src (i+1) != src 203) = true ↔ i+1 < 203 := by
      rw [bne_iff_ne, Ne, ← BitVec.toNat_inj, src_nat (by omega), src_nat (by decide)]
      omega
    simp only [x, show u.getReg .x11 = src 203 from cur.last, test]
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  · intro p
    exact Scan.Bitmap.byte_store s p (dst i) (s.getByte (src i))

structure BytesCopied (s t : MachineState) (i : Nat) : Prop where
  regs : RegsPreserved [.x5,.x12,.x13] s t
  high : ∀ j, i ≤ j → j < 203 → t.getByte (dst j) = s.getByte (src j)
  other : ∀ p, (∀ j, i ≤ j → j < 203 → p ≠ dst j) → t.getByte p = s.getByte p

private theorem walk (left : Nat) (eq : i + left = 203) (cur : Cursor s i) :
    ∃ t, Steps image s (5*left) (5*left) t ∧ t.pc = 0x68d4 ∧ BytesCopied s t i := by
  induction left generalizing i s with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨s, .refl _, cur.pc.trans (if_neg (by decide)), fun _ _ => rfl,
      fun _ _ _ => False.elim (by omega), fun _ _ => rfl⟩
  | succ left ih =>
    obtain ⟨u, first, next, regs, mem⟩ := step cur (by omega)
    obtain ⟨t, rest, pc, c⟩ := ih (i := i+1) (by omega) next
    refine ⟨_, (first.trans rest).of_eq (by omega) (by omega), pc,
      fun r hr => (c.regs r hr).trans (regs r hr), ?_, ?_⟩
    · intro j lo hi
      by_cases e : j = i
      · subst j
        rw [c.other, mem, if_pos rfl]
        intro k l h same
        have := congrArg BitVec.toNat same
        rw [dst_nat (by omega), dst_nat (by omega)] at this
        omega
      · rw [c.high j (by omega) hi, mem, if_neg]
        intro same
        have := congrArg BitVec.toNat same
        rw [src_nat (by omega), dst_nat (by omega)] at this
        omega
    · intro p hp
      rw [c.other p (fun j l => hp j (by omega)), mem, if_neg (hp i le_rfl (by omega))]

/-- Starting just after the final digit returns, copy exactly the 203
little-endian high bytes and stop at the status instruction. -/
theorem transfer (pc : s.pc = 0x68b4) (temp : s.getReg .x5 = 0x72000) :
    ∃ t, Steps image s 1018 1018 t ∧ t.pc = 0x68d4 ∧
      RegsPreserved [.x5,.x11,.x12,.x13] s t ∧
      (∀ j, j < 203 → t.getByte (dst j) = s.getByte (src j)) ∧
      ∀ p, (p.toNat < 2629 ∨ 2832 ≤ p.toNat) → t.getByte p = s.getByte p := by
  have init := symRun_sound setup setup_at s pc True.intro
  have cur : Cursor (setup.res.toState s) 0 := by
    refine ⟨rfl, temp, rfl, ?_⟩
    change s.getReg .x5 + 203 = _
    rw [temp]
    rfl
  obtain ⟨t, run, endPC, c⟩ := walk 203 rfl cur
  refine ⟨t, init.trans run, endPC, ?_, fun j hj => c.high j (Nat.zero_le _) hj, ?_⟩
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | exact c.regs _ (by decide)
  · intro p hp
    apply c.other
    intro j _ hj e
    rw [e, dst_nat (by omega)] at hp
    omega

#print axioms transfer
end Alias29.U2752.Signer.PackTail
