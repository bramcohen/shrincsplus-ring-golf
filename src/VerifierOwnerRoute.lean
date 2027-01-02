import SymIrAbbrev2752
import VerifierOwnerPacket
import VerifierOwnerPayload
import VerifierRing2752
namespace Alias29.U2752.Verifier.OwnerRoot
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open OracleComp

abbrev Away (p : Word) := p.toNat < 4096 ∨ 4192 ≤ p.toNat

structure Reduced (s t : MachineState) (ans : BitVec 256) : Prop where
  pc : t.pc = 7420
  low : t.getReg .x10 = ans.extractLsb' 0 64
  high : t.getReg .x11 = PathMerge.upper ans
  clear : t.getReg .x12 = 0
  regs : RegsPreserved changed s t
  mem : ∀ p, Away p → t.getMem p = s.getMem p

abbrev reduce.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (.bin .remu e1 (eC 131))
  let e3 := (bL e2 (eC 56))
  ⟨⟨{ RegFile.init with r6 := e3, r7 := (eC 131), r10 := (.ld (eR .x12)), r11 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 8)) (eC 8)) e3), r12 := (eC 0) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x1cfc), .fuel, 10, 13⟩
theorem reduce : (symRun {} (part 221 10) (pc 221) 10) = some reduce.res := by rfl

variable {s t u : MachineState} {ans : BitVec 256}

theorem Request.reply (a : Request s t) (ans : BitVec 256) :
    ∃ u, Steps image (writeHash t ans) 10 13 u ∧ Reduced s u ans := by
  let v := writeHash t ans
  have hp : v.pc = 7380 := by change t.pc + 4 = _; rw [a.pc];rfl
  have dst : v.getReg .x12 = 4160 := a.dst
  have ok : reduce.res.obligs v := by
    simp only [Result.obligs,reduce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst]
    decide
  have st := run 221 10 reduce (by decide) v hp ok
  have read (j : Nat) (hj : j < 4) :
      v.getMem (4160 + BitVec.ofNat 64 (8*j)) = ans.extractLsb' (64*j) 64 := by
    unfold v; rw [writeHash,a.dst]; interval_cases j <;> rfl
  have lo : v.getMem (v.getReg .x12) = ans.extractLsb' 0 64 := by rw [dst];exact read 0 (by decide)
  have mid : v.getMem (v.getReg .x12 + 8#64) = ans.extractLsb' 64 64 := by
    rw [dst]; exact read 1 (by decide)
  have hi : v.getMem (v.getReg .x12 + 16#64) = ans.extractLsb' 128 64 := by
    rw [dst]; exact read 2 (by decide)
  have before : RegsPreserved changed s v := a.regs
  refine ⟨_,st,rfl,lo,?_,rfl,before.trans (SymState.regsPreserved (clob := changed)
    rfl v _) (fun _ h => h) (fun _ h => h),?_⟩
  · simp only [Result.toState_getReg,reduce.res,RegFile.get,E.eval,BinOp.eval,mid,hi]
    rfl
  · intro p far
    change v.getMem p = _
    unfold v
    rw [writeHash,a.dst]
    simp only [MachineState.getMem_setPC,MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd far (by decide))]
    exact a.mem _ (by unfold Away at far;omega)

theorem Reduced.value (a : Reduced s t ans) :
    (t.getReg .x11 ++ t.getReg .x10).toNat =
      (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % 131) * 2^120 := by
  rw [a.high,a.low]
  exact PathMerge.parent_value ans

theorem root (h : Hash) (hp : s.pc = 7260) :
    ∃ t, Reduced s t (h (query s)) ∧ FixedSegment image h (Eq t) s 1 42 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+40) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 172 1 := by
  obtain ⟨u,start,r⟩ := prepare hp
  obtain ⟨t,finish,post⟩ := r.reply (h (hashInput u))
  have one : (hashInput u).blocks = 1 := by rw [r.exact];rfl
  rw [r.exact] at post
  refine ⟨t,post,?_,?_⟩
  · rw [← one]
    exact .steps start (.hash r.op r.mode r.valid (.steps finish (.next rfl)))
  · intro fuel
    rw [show fuel+40 = fuel+10+1+29 from rfl, start.execute,evalWithAnswerFn_map,
      evaluated_hash_step h _ r.op r.mode r.valid,one,finish.execute,evalWithAnswerFn_map,
      Execution.charge_charge,Execution.charge_charge]
    rfl
end
section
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

abbrev init.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 0x1000), r20 := (eR .x10), r21 := (eR .x11), r22 := (.ld (eC 0x1110)), r24 := (eC 0x5000), r25 := (bA (.ld (eC 0x1118)) (eC 0xffffffffffffffff)), r26 := (eC 0x600), r27 := (.ld (eC 0x10e0)), r28 := (eC 0) }, [], []⟩, (eC 0x1d28), .fuel, 11, 11⟩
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open Uniform2752.Digest (Accepted)
open RingDigits (positions routeOf)
open Alias29.Images.Fields (height)
open Uniform2754.Calls.Wire (Root)

def depth (a : Accepted) := height (positions a).2.1.val (positions a).2.2.2.val

theorem depth_eq (a : Accepted) :
    depth a = 4 + Locate.profileOf a % 2 + Locate.profileOf a / 2 := by
  let c := (positions a).2.1.val
  let r := (positions a).2.2.2.val
  have profile : Locate.profileOf a = (if c < 960 then 0 else 1) + (if r < 312 then 0 else 2) := rfl
  rw [profile]
  change height c r = _
  by_cases hc : c < 960 <;> by_cases hr : r < 312 <;> simp [height,hc,hr]

def site (a : Accepted) : Fin 64 :=
  ⟨(routeOf a).1.val % 2^depth a, by
    apply Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    unfold depth height
    split_ifs <;> decide⟩

def location (a : Accepted) : Fin (2^48) :=
  let p := positions a
  ⟨p.1.val + p.2.1.val*2^9 + p.2.2.1.val*2^19 + p.2.2.2.val*2^28, by omega⟩

structure Route (s : MachineState) (a : Accepted) : Prop where
  position : s.getMem 4320 = BitVec.ofNat 64 (location a).val
  tail : s.getMem 4360 = BitVec.ofNat 64 (routeOf a).2.val
  index : s.getMem 4368 = BitVec.ofNat 64 (site a).val
  levels : s.getMem 4376 = BitVec.ofNat 64 (depth a)
  profile : s.getMem 4392 = BitVec.ofNat 64 (Locate.profileOf a)

variable {s t u : MachineState} {a : Accepted}

theorem Route.of_unpack (e : RingDigits.AtUnpack s t a) : Route t a := by
  refine ⟨?_,e.header 4360 (by decide),e.header 4368 (by decide),e.header 4376 (by decide),e.profile⟩
  rw [e.header 4320 (by decide)]
  let p := positions a
  change BitVec.ofNat 64 p.1.val ||| (BitVec.ofNat 64 p.2.1.val <<< (9 : Nat)) |||
    (BitVec.ofNat 64 p.2.2.1.val <<< (19 : Nat)) ||| (BitVec.ofNat 64 p.2.2.2.val
      <<< (28 : Nat)) = _
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rfl

theorem Route.keep (r : Route s a)
    (same : ∀ p : Word, 4320 ≤ p.toNat → p.toNat < 4400 → t.getMem p = s.getMem p) :
    Route t a :=
  ⟨(same _ (by decide) (by decide)).trans r.position,
   (same _ (by decide) (by decide)).trans r.tail,
   (same _ (by decide) (by decide)).trans r.index,
   (same _ (by decide) (by decide)).trans r.levels,
   (same _ (by decide) (by decide)).trans r.profile⟩

theorem Ready.route {ans : BitVec 256} (r : Ready s t ans) (d : Route s a) :
    Route t a ∧ t.getReg .x22 = BitVec.ofNat 64 (site a).val ∧
    t.getReg .x25 = BitVec.ofNat 64 (3 + Locate.profileOf a % 2 + Locate.profileOf a / 2) ∧
    t.getReg .x27 = BitVec.ofNat 64 (location a).val ∧ (site a).val < 2^depth a := by
  refine ⟨d.keep (fun p lo _ => r.mem _ (.inr (by omega))), r.index.trans d.index, ?_,
    r.tree.trans d.position, Nat.mod_lt _ (by positivity)⟩
  rw [r.limit,d.levels,depth_eq,show 4+Locate.profileOf a%2+Locate.profileOf a/2 =
    3+Locate.profileOf a%2+Locate.profileOf a/2+1 by omega,BitVec.ofNat_add]
  exact add_sub_cancel_right _ _

theorem Route.packet (r : Route s a) (x y : Fin (2^129))
    (left : RingSibling.node s = RingSibling.ofField x.val)
    (right : RingSibling.peer s = RingSibling.ofField y.val) :
    Matches s (Root.mk (location a) (site a) x y) :=
  ⟨r.position,r.index,left,right⟩
end
end Alias29.U2752.Verifier.OwnerRoot
