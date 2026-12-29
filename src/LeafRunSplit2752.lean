import LeafTreeCall
import SignEntry2752

/-! Factor the two loaded runs at the return of all 412 HT3 leaves.
Unused instruction fuel and the remaining cycle allowance differ. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {p : Program} {x : ShrincsGolf.Input legacy2752.sizes p} {h : Hash} {t : MachineState}
  {i j b : Nat}

def remaining (p : Program) (h : Hash) (t : MachineState) (i : Nat) : Execution :=
  evalWithAnswerFn h (Riscv.execute (legacy2752.image p) (CYCLE_LIMIT-i) t)

/-- All three projections refer to the same suffix, including runs
that fail or run out of fuel. -/
structure Split (p : Program) (x : ShrincsGolf.Input legacy2752.sizes p)
    (h : Hash) (t : MachineState) (i j b : Nat) : Prop where
  output : (evalWithAnswerFn h (legacy2752.run p x)).output =
    if (remaining p h t i).exit = .success then
      some (readOutput legacy2752.sizes legacy2752.layout p (remaining p h t i).state)
    else none
  cycles : (evalWithAnswerFn h (legacy2752.run p x)).cycles = j + (remaining p h t i).cycles
  blocks : (evalWithAnswerFn h (legacy2752.run p x)).compressions =
    b + (remaining p h t i).compressions

theorem Split.of_prefix (fits : i ≤ CYCLE_LIMIT)
    (run : ∀ fuel, evalWithAnswerFn h (Riscv.execute (legacy2752.image p) (fuel+i)
      (initialState legacy2752 p x)) =
      (evalWithAnswerFn h (Riscv.execute (legacy2752.image p) fuel t)).charge j b) :
    Split p x h t i j b := by
  have path := run (CYCLE_LIMIT-i)
  rw [Nat.sub_add_cancel fits] at path
  constructor <;> simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
    path,Execution.charge,remaining]
  rfl

theorem Split.cycle_limit (q : Split p x h t i j b) :
    (evalWithAnswerFn h (legacy2752.run p x)).cycles < CYCLE_LIMIT ↔
      (remaining p h t i).cycles < CYCLE_LIMIT-j := by
  rw [q.cycles]
  omega

theorem Split.compression_limit (q : Split p x h t i j b) (limit : Nat) :
    (evalWithAnswerFn h (legacy2752.run p x)).compressions ≤ limit ↔
      b ≤ limit ∧ (remaining p h t i).compressions ≤ limit-b := by
  rw [q.blocks]
  omega

theorem keygen_split (sk : SecretKey) (h : Hash) :
    let s := initialState legacy2752 .keygen sk
    ∃ t, Runs .keygen h s t 29215308 87035337 380723 ∧
      AtPorts .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      Split .keygen sk h t 29215308 87035337 380723 := by
  obtain ⟨t,run,data⟩ := keygen Signer.image Verifier.image sk h
  exact ⟨t,run,data,Split.of_prefix (by decide) run⟩

theorem signer_split (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t, Runs .sign h s t 31165300 88986565 380723 ∧
      AtPorts .sign h (sk.extractLsb' 128 128) 0x1010 0x18d0 t ∧
      Split .sign (sk,msg) h t 31165300 88986565 380723 := by
  obtain ⟨start,inv⟩ := Signer.Entry.start sk msg
  have reads : (readBuffer (initialState legacy2752 .sign (sk,msg)) 0 32,
      readBuffer (initialState legacy2752 .sign (sk,msg)) 48 32) = (sk,msg) :=
    (Signer.Entry.initial sk msg).inputs
  have key : readBuffer (Signer.Entry.treeState
      (initialState legacy2752 .sign (sk,msg))) 0 32 = sk := (Prod.mk.inj reads).1
  obtain ⟨t,run,data⟩ := signer inv.pc inv.index key h
  rw [inv.ret,inv.base] at data
  have path := join (steps (m := .sign) start) run
  exact ⟨t,path,data,Split.of_prefix (by decide) path⟩

#print axioms Split.of_prefix
#print axioms Split.cycle_limit
#print axioms Split.compression_limit
#print axioms keygen_split
#print axioms signer_split
end Alias29.U2752.LeafAll
