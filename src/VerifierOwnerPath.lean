import VerifierOwnerReply

/-! Transfer the reduced parent to the first path loop. The exact
handoff keeps the complete input, metadata and all unpacked fields. -/
namespace Alias29.U2752.Verifier.OwnerRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open OracleComp

theorem owner_at : CodeAt image 7420 owner := by
  apply CodeAt.of_append (pre := entry ++ position ++ ringDigits ++ unpack ++ ring)
    (post := layers ++ top ++ compareKey)
  · simp only [image,code,List.append_assoc]
  · decide +kernel
  · decide +kernel

abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0x1000#64), r20 := (.reg .x10), r21 := (.reg .x11), r22 := (.ld (.c 0x1110#64)), r24 := (.c 0x5000#64), r25 := (.bin .add (.ld (.c 0x1118#64)) (.c 0xffffffffffffffff#64)), r26 := (.c 0x600#64), r27 := (.ld (.c 0x10e0#64)), r28 := (.c 0#64) }, [], []⟩, (.c 0x1d28#64), .fuel, 11, 11⟩
theorem init : (symRun {} (owner.take 11) 7420 11) = some init.res := by rfl

def scratch :=
  [Reg.x5,.x6,.x7,.x8,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
   .x20,.x21,.x22,.x24,.x25,.x26,.x27,.x28]

structure Ready (s t : MachineState) (ans : BitVec 256) : Prop where
  pc : t.pc = 7464
  node : t.getReg .x21 ++ t.getReg .x20 = PathMerge.parent ans
  index : t.getReg .x22 = s.getMem 4368
  ptr : t.getReg .x24 = Combine.slot 0x5000 0
  limit : t.getReg .x25 = s.getMem 4376 - 1
  kind : t.getReg .x26 = 1536
  tree : t.getReg .x27 = s.getMem 4320
  level : t.getReg .x28 = 0
  regs : RegsPreserved scratch s t
  mem : ∀ p, Away p → t.getMem p = s.getMem p

variable {s t u : MachineState} {ans : BitVec 256}

theorem Reduced.setup (a : Reduced s t ans) :
    ∃ u, Steps image t 11 11 u ∧ Ready s u ans := by
  have code : CodeAt image 7420 (owner.take 11) := CodeAt.sub owner_at 0 11 (by decide +kernel)
  have st := symRun_sound init code t a.pc trivial
  refine ⟨_,st,rfl,?_,a.mem 4368 (by decide),rfl,?_,rfl,a.mem 4320 (by decide),rfl,?_,a.mem⟩
  · change t.getReg .x11 ++ t.getReg .x10 = PathMerge.parent ans
    rw [a.high,a.low];rfl
  · change t.getMem 4376 + 18446744073709551615#64 = _
    rw [a.mem _ (by decide), sub_eq_add_neg];rfl
  · exact a.regs.trans (SymState.regsPreserved
      (clob := [.x5,.x20,.x21,.x22,.x24,.x25,.x26,.x27,.x28]) rfl t _)
      (by simp [changed,scratch]) (by simp [scratch])

theorem Ready.amount (a : Ready s t ans) :
    let v := (t.getReg .x20).toNat + 2^64 * (t.getReg .x21).toNat
    v = (PathMerge.parent ans).toNat ∧ v < 131 * 2^120 := by
  constructor
  · rw [← a.node,BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (t.getReg .x20).isLt,
      Nat.mul_comm]
  · have e := congrArg BitVec.toNat a.node
    rw [BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (t.getReg .x20).isLt,
      PathMerge.parent_value] at e
    have := (ans.extractLsb' 0 120).isLt
    omega

/-- The path reader sees its original field value and sibling modulus. -/
theorem Ready.records (a : Ready s t ans) (i : Fin 36) :
    let p := Combine.slot 0x5000 i.val
    Combine.record t p = Combine.record s p ∧ t.getMem (p+24) = s.getMem (p+24) := by
  let p := Combine.slot 0x5000 i.val
  have same (k : Word) (hk : k.toNat ≤ 24) : t.getMem (p+k) = s.getMem (p+k) := by
    apply a.mem
    right
    have hi := i.isLt
    simp only [p,Combine.slot,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have b := same 0 (by decide)
  rw [add_zero] at b
  change Combine.record t p = Combine.record s p ∧ _
  rw [Combine.record,Combine.record,b,same 8 (by decide),same 16 (by decide)]
  exact ⟨rfl,same 24 (by decide)⟩

theorem execute (h : Hash) (hp : s.pc = 7260) :
    ∃ t, Ready s t (h (query s)) ∧ FixedSegment image h (Eq t) s 1 53 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+51) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 183 1 := by
  obtain ⟨u,red,segment,resume⟩ := root h hp
  obtain ⟨t,st,out⟩ := red.setup
  have tail : FixedSegment image h (Eq t) u 0 11 := .steps st (.next rfl)
  refine ⟨t,out,segment.bind (by rintro _ rfl; exact tail),fun fuel => ?_⟩
  rw [show fuel+51 = fuel+11+40 from rfl,resume,st.execute,evalWithAnswerFn_map,
    Execution.charge_charge]

#print axioms Reduced.setup
#print axioms Ready.amount
#print axioms Ready.records
#print axioms execute
end Alias29.U2752.Verifier.OwnerRoot
