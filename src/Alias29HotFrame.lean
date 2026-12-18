import Alias29ScanRun
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 450000
set_option maxRecDepth 4000
def Frame (s t : MachineState) : Prop :=
  track t = track s ∧ ∀ a : Word, 4192 ≤ a.toNat → t.getMem a = s.getMem a

theorem responseFrame (s : MachineState) (a : BitVec 256) : Frame s (response s a) := by
  refine ⟨rfl,?_⟩
  intro x hx
  have ne (b : Word) (hb : b.toNat < 4192) : x ≠ b := by intro h; rw [h] at hx; omega
  have h1 := ne 4104#64 (by decide)
  have h2 := ne 4112#64 (by decide)
  have h3 := ne 4160#64 (by decide)
  have h4 := ne 4168#64 (by decide)
  have h5 := ne 4176#64 (by decide)
  have h6 := ne 4184#64 (by decide)
  change (if x == 4184#64 then a.extractLsb' 192 64 else
          if x == 4176#64 then a.extractLsb' 128 64 else
          if x == 4168#64 then a.extractLsb' 64 64 else
          if x == 4160#64 then a.extractLsb' 0 64 else (beforeHash s).getMem x) = _
  simp only [beq_iff_eq, h3,h4,h5,h6, if_false]
  unfold beforeHash
  apply Result.toState_getMem_frame
  intro p hp
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact h2
  · exact h1

theorem maskHigh (a b : Word) (hl : 4192 ≤ b.toNat) (hu : b.toNat ≤ 397312) :
    4192 ≤ (((a >>> (6 : Nat)) <<< (3 : Nat)) + b).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt
  generalize a.toNat = x at *
  generalize b.toNat = y at *
  rw [Nat.mod_eq_of_lt (show x/64*8 < 2^64 by omega),
      Nat.mod_eq_of_lt (show x/64*8+y < 2^64 by omega)]
  omega

theorem tableHigh (v : Word) :
    4192 ≤ (alignToDword ((rv64_remu v 5265 <<< (2 : Nat)) + 16736256)).toNat := by
  rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hv : (rv64_remu v 5265).toNat < 5265 := Nat.mod_lt _ (by decide)
  generalize (rv64_remu v 5265).toNat = x at *
  change 4192 ≤ (x * 4 % 2^64 + 16736256) % 2^64 - (x * 4 % 2^64 + 16736256) % 2^64 % 8
  rw [Nat.mod_eq_of_lt (show x*4 < 2^64 by omega),
      Nat.mod_eq_of_lt (show x*4+16736256 < 2^64 by omega)]
  omega

def picks (s : MachineState) (a : BitVec 256) :=
  gates s (a.extractLsb' 78 50 |>.zeroExtend 64) (a.extractLsb' 130 62 |>.zeroExtend 64)
    (a.extractLsb' 193 63 |>.zeroExtend 64) (a.extractLsb' 0 64)
theorem Frame.gate {s t : MachineState} (f : Frame s t)
    (h1 : s.getReg .x1 = 16736256#64) (h26 : s.getReg .x26 = 5265#64)
    (v w z raw : Word) : gates t v w z raw = gates s v w z raw := by
  obtain ⟨e,m⟩ := f
  simp only [track, Prod.mk.injEq] at e
  have r1 : t.getReg .x1 = s.getReg .x1 := by tauto
  have r3 : t.getReg .x3 = s.getReg .x3 := by tauto
  have r4 : t.getReg .x4 = s.getReg .x4 := by tauto
  have r13 : t.getReg .x13 = s.getReg .x13 := by tauto
  have r14 : t.getReg .x14 = s.getReg .x14 := by tauto
  have r15 : t.getReg .x15 = s.getReg .x15 := by tauto
  have r16 : t.getReg .x16 = s.getReg .x16 := by tauto
  have r17 : t.getReg .x17 = s.getReg .x17 := by tauto
  have r22 : t.getReg .x22 = s.getReg .x22 := by tauto
  have r23 : t.getReg .x23 = s.getReg .x23 := by tauto
  have r24 : t.getReg .x24 = s.getReg .x24 := by tauto
  have r25 : t.getReg .x25 = s.getReg .x25 := by tauto
  have r26 : t.getReg .x26 = s.getReg .x26 := by tauto
  have r27 : t.getReg .x27 = s.getReg .x27 := by tauto
  have hf (base key : Word) (hl : 4192 ≤ base.toNat) (hu : base.toNat ≤ 397312) :
      forbidden t base key = forbidden s base key := by
    unfold forbidden
    rw [m _ (maskHigh key base hl hu)]
  have htop (key : Word) := hf 393216 key (by decide) (by decide)
  have hpair (key : Word) := hf 397312 key (by decide) (by decide)
  have hh (row x y : Word) : hit t row x y = hit s row x y := by
    simp only [hit,r22,r23,clearPair,htop,hpair]
  have lut : t.getWord32 ((rv64_remu v 5265#64 <<< (2 : Nat)) + 16736256#64) =
      s.getWord32 ((rv64_remu v 5265#64 <<< (2 : Nat)) + 16736256#64) := by
    unfold MachineState.getWord32
    have he : t.getMem (alignToDword ((rv64_remu v 5265#64 <<< (2 : Nat)) + 16736256#64)) =
        s.getMem (alignToDword ((rv64_remu v 5265#64 <<< (2 : Nat)) + 16736256#64)) :=
      m _ (tableHigh v)
    rw [he]
  simp only [gates, positioned, zone0, zone1, zone2, hh, r3, r4, r13, r14, r15, r16, r17,
    r24, r25, r26, r27, r1, h1, h26, lut]

theorem takeBits (a : BitVec 256) (off n : Nat) (hn : n ≤ 64) :
    (a.extractLsb' off 64 >>> n) = (a.extractLsb' (off+n) (64-n)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, Nat.add_assoc, show n+i < 64 ↔ i < 64-n by omega]

theorem picks_eq {s : MachineState} (hs : Ready s) (a : BitVec 256) :
    A1 (response s a) = picks s a := by
  have l0 : (response s a).getMem ((response s a).getReg .x12) = a.extractLsb' 0 64 := rfl
  have l1 : limb (response s a) 8 = a.extractLsb' 64 64 := rfl
  have l2 : limb (response s a) 16 = a.extractLsb' 128 64 := rfl
  have l3 : limb (response s a) 24 = a.extractLsb' 192 64 := rfl
  unfold A1 picks
  rw [l1,l2,l3,l0,takeBits a 64 14 (by decide),takeBits a 128 2 (by decide),
    takeBits a 192 1 (by decide)]
  exact (responseFrame s a).gate hs.2.1 hs.2.2.2.1 _ _ _ _

theorem live_iff (s : MachineState) (hs : Ready s) (a : BitVec 256) :
    (next s a).pc = Sign.PC_hot_live ↔ picks s a = true := by
  rw [← picks_eq hs a]
  unfold next
  rw [dif_pos hs]
  exact (((trial s hs).2.2.2.2.2 a).choose_spec.choose_spec.choose_spec).2.2.2.2
#print axioms live_iff
end Alias29.Images.Hot
