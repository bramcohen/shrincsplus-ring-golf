import Alias29RingPut
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false

structure Reply (s : MachineState) (hdr : Word) (j k : Nat) (v : MachineState) (a : BitVec 256) (c : ExecCost) : Prop where
  pos : v.pc = pc j
  port : Port v hdr
  frame : MemEqOutside Pk.hashBufRange s v
  regs : RegsPreserved puts s v
  lo : v.getMem 4160#64 = a.extractLsb' 0 64
  mid : v.getMem 4168#64 = a.extractLsb' 64 64
  high : v.getMem 4176#64 = a.extractLsb' 128 64
  cost : c = ⟨k+1,k+130,1,1⟩

theorem execute {s t : MachineState} {hdr serial : Word} {x y : Node} {k j : Nat}
    (v : Steps Sign.image s k k t) (hp : t.pc + 4#64 = pc j)
    (hf : fetch Sign.image t = some (.base .ECALL)) (p : Loaded s t hdr serial x y) :
    SimRun Sign.image s (hQuery (ringQ hdr serial x y)) (k+1) (Reply s hdr j k) := by
  have e := SimRun.of_hash hf p.port.op p.port.valid p.exactQ
  refine (SimRun.steps_then v e).conseq le_rfl ?_
  rintro u a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hh := Pk.writeHash_getMem_words t a
  rw [p.port.dst] at hh
  have eq (z : Word) (hz : z.toNat < 4160 ∨ 4192 ≤ z.toNat) : (writeHash t a).getMem z = t.getMem z := by
    apply Pk.writeHash_getMem_ne <;> rw [p.port.dst] <;> rintro rfl <;> exact absurd hz (by decide)
  have g := Pk.writeHash_regsPreserved puts t a
  refine ⟨by rw [writeHash_pc];exact hp,
    ⟨p.port.op,p.port.src,p.port.len,p.port.dst,(eq _ (by decide)).trans p.port.a,(eq _ (by decide)).trans p.port.b⟩,
    ?_,fun r h => (g r h).trans (p.regs r h),hh.1,hh.2.1,hh.2.2.1,?_⟩
  · intro z hz
    have u := hz (4096,4192) (by simp [Pk.hashBufRange])
    refine (eq z ?_).trans (p.frame z hz)
    simp only at u;omega
  · simp only [ExecCost.add,Nat.zero_add,Nat.add_zero];rfl

theorem pairRun {s : MachineState} {hdr : Word} {x y : Node} (p : Port s hdr)
    (a : NodeRegs s .x13 .x14 .x15 x) (b : NodeRegs s .x16 .x17 .x18 y)
    (hp : s.pc = pc 136) :
    SimRun Sign.image s (hQuery (ringQ hdr (s.getReg .x28) x y)) 22 (Reply s hdr 158 21) := by
  obtain ⟨t,j,pt,h⟩ := pair s p a b hp
  apply execute j (by rw [pt];rfl) _ h
  rw [CodeAt.fetch_at Sections.sign_CODE_bgs_sign_at 157 0x00000073#32 rfl t pt,decode_ecall]

theorem monoRun {s : MachineState} {hdr : Word} {x : Node} (seed : Bool) (p : Port s hdr)
    (a : NodeRegs s .x13 .x14 .x15 x) (hp : s.pc = pc (if seed then 100 else 169)) :
    SimRun Sign.image s (hQuery (ringQ hdr (s.getReg .x28) x 0)) 14
      (Reply s hdr (if seed then 114 else 183) 13) := by
  obtain ⟨t,j,pt,h⟩ := monoPut seed s p a hp
  apply execute j (by rw [pt];cases seed <;> rfl) _ h
  cases seed
  · rw [CodeAt.fetch_at Sections.sign_CODE_bgs_sign_at 182 0x00000073#32 rfl t pt,decode_ecall]
  · rw [CodeAt.fetch_at Sections.sign_CODE_bgs_sign_at 113 0x00000073#32 rfl t pt,decode_ecall]

#print axioms pairRun
#print axioms monoRun
end Alias29.Images.Ring
