import VerifierImage2752
import SignHistoryBitmapUpdate

/-! Execution of the first part of the 2,752-byte verifier's unpacker.
The byte loop starts at an unaligned signature offset. The final store
clears one more byte to finish the 51st limb, even on nonzero memory. -/
namespace Alias29.U2752.Verifier.CopyHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem unpack_at : CodeAt image 5856 unpack := by
  apply CodeAt.of_append (pre := entry ++ position ++ ringDigits)
    (post := ring ++ owner ++ layers ++ top ++ compareKey)
  · simp only [image, code, List.append_assoc]
  · decide +kernel
  · decide +kernel

theorem copy_at : CodeAt image 5856 copyHigh :=
  CodeAt.sub unpack_at 0 14 (by decide +kernel)

def setupCode := copyHigh.take 8
def advanceCode := (copyHigh.drop 10).take 3

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0xa45#64), r6 := (.c 0x6000#64), r7 := (.c 0xb10#64), r11 := (.c 0x60c8#64), r31 := (.c 0x6000#64) }, [], []⟩, (.c 0x1700#64), .fuel, 8, 8⟩
theorem setup : (symRun {} setupCode 5856 8) = some setup.res := by rfl
abbrev advance.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (.bin .add (.reg .x6) (.c 1#64)) }, [], []⟩, (.ite .ltu e0 (.reg .x7) (.c 0x1700#64) (.c 0x1714#64)), .branch, 3, 3⟩
theorem advance : (symRun {} advanceCode 5896 3) = some advance.res := by rfl

def src (i : Nat) := BitVec.ofNat 64 (2629+i)
def dst (i : Nat) := BitVec.ofNat 64 (0x6000+i)

variable {s t u : MachineState} {i : Nat}

theorem src_nat (hi : i ≤ 203) : (src i).toNat = 2629+i := by
  rw [src, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem dst_nat (hi : i ≤ 203) : (dst i).toNat = 0x6000+i := by
  rw [dst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private structure Cursor (t : MachineState) (i : Nat) : Prop where
  pc : t.pc = if i < 203 then 5888 else 5908
  fromPtr : t.getReg .x5 = src i
  toPtr : t.getReg .x6 = dst i
  stop : t.getReg .x7 = src 203
  base : t.getReg .x31 = dst 0
  top : t.getReg .x11 = dst 200

private def loadedByte (t : MachineState) (i : Nat) :=
  (t.setReg .x8 ((t.getByte (src i)).zeroExtend 64)).setPC 5892

private def storedByte (t : MachineState) (i : Nat) :=
  ((loadedByte t i).setByte (dst i) (t.getByte (src i))).setPC 5896

private theorem byte_pair (cur : Cursor t i) (hi : i < 203) :
    Steps image t 2 2 (storedByte t i) := by
  have read : accessValid (src i) 1 = true := by
    simp [accessValid, rangeValid, MEMORY_BYTES, src_nat (by omega : i ≤ 203)]
    omega
  have write : accessValid (dst i) 1 = true := by
    simp [accessValid, rangeValid, MEMORY_BYTES, dst_nat (by omega : i ≤ 203)]
    omega
  have pc := cur.pc.trans (if_pos hi)
  have load : fetch image t = some (.base (.LBU .x8 .x5 0)) :=
    (CodeAt.fetch_at copy_at 8 _ rfl t pc).trans rfl
  have store : fetch image (loadedByte t i) = some (.base (.SB .x6 .x8 0)) :=
    (CodeAt.fetch_at copy_at 9 _ rfl _ rfl).trans rfl
  have ld : ordinaryStep t (.base (.LBU .x8 .x5 0)) = some (loadedByte t i) := by
    rw [classify_sound (m := .load .bu .x8 .x5 0#64) rfl, Micro.exec, BitVec.add_zero,
      cur.fromPtr, LoadKind.width, if_pos read, pc]
    rfl
  have cut (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
    apply BitVec.eq_of_toNat_eq
    simp
  have sb : ordinaryStep (loadedByte t i) (.base (.SB .x6 .x8 0)) = some (storedByte t i) := by
    rw [classify_sound (m := .store .b .x6 .x8 0#64) rfl, Micro.exec, BitVec.add_zero,
      show (loadedByte t i).getReg .x6 = dst i from cur.toPtr, StoreKind.width, if_pos write]
    change some (((loadedByte t i).setByte (dst i)
      (((t.getByte (src i)).zeroExtend 64).truncate 8)).setPC 5896) = _
    rw [cut]
    rfl
  exact .step load ld (.step store sb (.refl _))

private theorem step (cur : Cursor t i) (hi : i < 203) :
    ∃ u, Steps image t 5 5 u ∧ Cursor u (i+1) ∧
      RegsPreserved [.x5,.x6,.x8] t u ∧
      (∀ p, u.getMem p = (t.setByte (dst i) (t.getByte (src i))).getMem p) ∧
      u.getReg .x8 = (t.getByte (src i)).zeroExtend 64 := by
  let v := storedByte t i
  have part : CodeAt image 5896 advanceCode := CodeAt.sub copy_at 10 3 (by decide)
  have run := symRun_sound advance part v rfl True.intro
  have x : v.getReg .x5 + 1 = src (i+1) := by
    rw [show v.getReg .x5 = src i from cur.fromPtr, src, src, ← Nat.add_assoc, BitVec.ofNat_add _ 1]
    rfl
  have y : v.getReg .x6 + 1 = dst (i+1) := by
    rw [show v.getReg .x6 = dst i from cur.toPtr, dst, dst, ← Nat.add_assoc, BitVec.ofNat_add _ 1]
    rfl
  refine ⟨_, (byte_pair cur hi).trans run, ⟨?_,x,y,cur.stop,cur.base,cur.top⟩, ?_, fun _ => rfl, rfl⟩
  · change (if (v.getReg .x5 + 1).ult (v.getReg .x7) then 5888 else 5908) = _
    have test : (src (i+1)).ult (src 203) = true ↔ i+1 < 203 := by
      rw [BitVec.ult, decide_eq_true_eq, src_nat (by omega), src_nat (by decide)]
      omega
    simp only [x, show v.getReg .x7 = src 203 from cur.stop, test]
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl

/-- The extra byte completes the top 32-bit limb. -/
def byte (s : MachineState) (j : Nat) : Byte :=
  if j < 203 then s.getByte (src j) else 0

structure Copied (s t : MachineState) (n : Nat) : Prop where
  high : ∀ j, j < n → t.getByte (dst j) = byte s j
  outside : ∀ p : Word, p.toNat < 0x6000 ∨ 0x6000 + n ≤ p.toNat → t.getByte p = s.getByte p
  frame : ∀ p : Word, p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat → t.getMem p = s.getMem p

private theorem Copied.push (a : Copied s t i) (hi : i ≤ 203)
    (w : ∀ p, u.getMem p = (t.setByte (dst i) (byte s i)).getMem p) :
    Copied s u (i+1) := by
  have bw (p : Word) : u.getByte p = if p = dst i then byte s i else t.getByte p := by
    rw [← Signer.Scan.Bitmap.byte_store]
    unfold MachineState.getByte
    rw [w]
  constructor
  · intro j hj
    rw [bw]
    by_cases h : j = i
    · subst j; exact if_pos rfl
    have ne : dst j ≠ dst i := by
      rw [Ne, ← BitVec.toNat_inj, dst_nat (by omega), dst_nat hi]
      omega
    rw [if_neg ne, a.high j (by omega)]
  · intro p hp
    have ne : p ≠ dst i := by
      rintro rfl
      rw [dst_nat hi] at hp
      omega
    rw [bw, if_neg ne, a.outside p (by omega)]
  · intro p hp
    have ne : p ≠ alignToDword (dst i) := by
      rintro rfl
      rw [alignToDword_toNat, dst_nat hi] at hp
      omega
    rw [w, MachineState.setByte, MachineState.getMem_setMem_ne ne, a.frame p hp]

def scratch : List Reg := [.x5,.x6,.x7,.x8,.x11,.x31]

private theorem walk (pc : s.pc = 5856) (i : Nat) (hi : i ≤ 203) :
    ∃ t, Steps image s (8 + 5*i) (8 + 5*i) t ∧ Cursor t i ∧
      Copied s t i ∧ RegsPreserved scratch s t ∧
      (∀ j, i = j+1 → t.getReg .x8 = (s.getByte (src j)).zeroExtend 64) := by
  induction i with
  | zero =>
    have part : CodeAt image 5856 setupCode := CodeAt.sub copy_at 0 8 (by decide)
    have run := symRun_sound setup part s pc True.intro
    refine ⟨_, run, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩,
      ?_, fun _ e => False.elim (by omega)⟩
    · intro j hj; omega
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  | succ i ih =>
    obtain ⟨t, run, cur, a, regs, _⟩ := ih (by omega)
    obtain ⟨u, more, next, keep, w, x8⟩ := step cur (by omega)
    have read := a.outside (src i) (.inl (by rw [src_nat (by omega)]; omega))
    rw [read, ← show byte s i = s.getByte (src i) from if_pos (by omega)] at w
    refine ⟨u, (run.trans more).of_eq (by omega) (by omega), next, a.push (by omega) w,
      regs.trans keep (fun _ h => h) ?_, ?_⟩
    · intro r hr
      simp [scratch] at hr ⊢
      tauto
    · intro j hj
      cases Nat.succ.inj hj
      rw [x8, read]

structure Ready (s t : MachineState) : Prop extends Copied s t 204 where
  pc : t.pc = 5912
  fromPtr : t.getReg .x5 = 2832
  toPtr : t.getReg .x6 = 0x60cb
  stop : t.getReg .x7 = 2832
  last : t.getReg .x8 = (s.getByte 2831).zeroExtend 64
  base : t.getReg .x31 = 0x6000
  top : t.getReg .x11 = 0x60c8
  regs : RegsPreserved scratch s t

/-- The final SB from x0 is outside the loop. The copy has no HASH
instructions and runs in 8 + 203 * 5 + 1 ordinary cycles. -/
theorem run (pc : s.pc = 5856) :
    ∃ u, Steps image s 1024 1024 u ∧ Ready s u := by
  obtain ⟨t, walkSteps, cur, a, regs, last⟩ := walk pc 203 le_rfl
  let u := (t.setByte (dst 203) 0).setPC 5912
  have here : t.pc = 5908 := cur.pc
  have op : fetch image t = some (.base (.SB .x6 .x0 0)) :=
    (CodeAt.fetch_at copy_at 13 _ rfl t here).trans rfl
  have sb : ordinaryStep t (.base (.SB .x6 .x0 0)) = some u := by
    rw [classify_sound (m := .store .b .x6 .x0 0#64) rfl, Micro.exec,
      BitVec.add_zero, cur.toPtr, StoreKind.width, if_pos (by decide), here]
    rfl
  have finish : Steps image t 1 1 u := .step op sb (.refl _)
  exact ⟨u, walkSteps.trans finish, a.push le_rfl (fun _ => rfl), rfl, cur.fromPtr, cur.toPtr,
    cur.stop, last 202 rfl, cur.base, cur.top, regs⟩

#print axioms run
end Alias29.U2752.Verifier.CopyHigh
