import SymIrAbbrev2752
import VerifierRow2752

/-! Owner-root packet of the 2,752-byte verifier. The last ring row
supplies two ordered labels. The old quarter-pair nonce in x30 is
not used. The instruction trace works even on arbitrary label words. -/
namespace Alias29.U2752.Verifier.OwnerRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

def address (s : MachineState) : Word := s.getMem 4320 ||| (s.getMem 4368 <<< (48 : Nat))

def header (x y : RingSibling.Label) : Word :=
  (((y.hi <<< (1 : Nat)) ||| x.hi) <<< (40 : Nat)) ||| 1280

def words (addr : Word) (x y : RingSibling.Label) : Nat → Word
  | 0 => header x y
  | 1 => addr
  | 2 => x.lo
  | 3 => x.mid
  | 4 => y.lo
  | 5 => y.mid
  | _ => 0

def packet (addr : Word) (x y : RingSibling.Label) :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl (words addr x y)

def query (s : MachineState) := packet (address s) (RingSibling.node s) (RingSibling.peer s)

def changed := [Reg.x5,.x6,.x7,.x8,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure Request (s t : MachineState) : Prop where
  pc : t.pc = 7376
  op : fetch image t = some (.base .ECALL)
  mode : t.getReg .x5 = 0
  src : t.getReg .x10 = 4096
  len : t.getReg .x11 = 64
  dst : t.getReg .x12 = 4160
  valid : hashArgumentsValid t = true
  exact : hashInput t = query s
  regs : RegsPreserved changed s t
  mem : ∀ p : Word, p.toNat < 4096 ∨ 4160 ≤ p.toNat → t.getMem p = s.getMem p

abbrev build.res : Result :=
  let e0 := (bL (eR .x18) (eC 1))
  let e1 := (bO e0 (eR .x15))
  let e2 := (bL e1 (eC 40))
  let e3 := (bO e2 (eC 0x500))
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := (eC 0x1000), r7 := e3, r8 := (eC 0x1000), r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1040), r13 := (eR .x14), r14 := (eR .x15), r15 := (eR .x16), r16 := (eR .x17), r17 := (eR .x18) }, [(⟨none, 0x1038#64⟩, (eC 0)), (⟨none, 0x1030#64⟩, (eC 0)), (⟨none, 0x1028#64⟩, (eR .x17)), (⟨none, 0x1020#64⟩, (eR .x16)), (⟨none, 0x1018#64⟩, (eR .x14)), (⟨none, 0x1010#64⟩, (eR .x13)), (⟨none, 0x1008#64⟩, (bO (.ld (eC 0x10e0)) (bL (.ld (eC 0x1110)) (eC 48)))), (⟨none, 0x1000#64⟩, e3)], []⟩, (eC 0x1cd0), .ecall, 29, 29⟩
theorem build : (symRun {} (part 191 30) (pc 191) 30) = some build.res := by rfl

theorem prepare {s : MachineState} (hp : s.pc = 7260) :
    ∃ t, Steps image s 29 29 t ∧ Request s t := by
  have ok : build.res.obligs s := trivial
  have st := run 191 30 build (by decide) s hp ok
  have op := symRun_ecall build (Forward.atPart 191 30 (by decide)) s ok rfl
  refine ⟨_,st,rfl,op,rfl,rfl,rfl,rfl,?_,?_,SymState.regsPreserved rfl s _,?_⟩
  · exact hashArgumentsValid_of _ 4096 4160 1 rfl rfl rfl le_rfl (by decide) (by decide)
      (by decide) (by decide)
  · apply hashInput_eq_mkQuery _ 4096 1 le_rfl _ rfl rfl (by decide) (by decide)
    intro j hj
    interval_cases j <;> rfl
  · intro p hp
    apply Result.toState_getMem_frame
    simp only [build.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval] at hp <;> exact absurd hp (by decide)

#print axioms prepare
end Alias29.U2752.Verifier.OwnerRoot
