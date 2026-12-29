import SignLogCapTermination2752
import SignReject

/-! See docs/reduction/SignLogCapGuard2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan (exitCode restoreCode restore restored halt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

def limit (j : ℕ) : Word := BitVec.ofNat 64 (2^25 - 2^21*j)

def guardPC (i j : ℕ) : Word := if Active i j then 0x1238 else 0x136c

variable {im : Image} {s : MachineState} {i j : ℕ}

theorem guard_step (code : CodeAt im 0x1360 exitCode) (pc : s.pc = 0x1368)
    (hi : i ≤ 2^25) (hj : j < 15)
    (ix : s.getReg .x25 = BitVec.ofNat 64 i) (lim : s.getReg .x26 = limit j) :
    Steps im s 1 1 (s.setPC (guardPC i j)) := by
  have op : fetch im s = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at code 2 _ rfl s pc).trans rfl
  have lt : (s.getReg .x25).ult (s.getReg .x26) = true ↔ Active i j := by
    rw [BitVec.ult,decide_eq_true_eq,ix,lim,limit,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : 2^25 - 2^21*j < 2^64)]
    unfold Active
    omega
  refine .step op ?_ (.refl _)
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,lt,pc,guardPC]
  split <;> rfl

theorem skip_steps (code : CodeAt im 0x1360 exitCode) (pc : s.pc = 0x1364)
    (live : Active i j) (ix : s.getReg .x25 = BitVec.ofNat 64 i)
    (lim : s.getReg .x26 = limit j) :
    Steps im s 2 2 ((s.setReg .x25 (BitVec.ofNat 64 (i+1))).setPC (guardPC (i+1) j)) := by
  let v := execInstrBr s (.ADDI .x25 .x25 1)
  have plus : fetch im s = some (.base (.ADDI .x25 .x25 1)) :=
    (CodeAt.fetch_at code 1 _ rfl s pc).trans rfl
  have vp : v.pc = 0x1368 := congrArg (· + 4) pc
  have val : s.getReg .x25 + 1 = BitVec.ofNat 64 (i+1) := by
    rw [ix,BitVec.ofNat_add]
    rfl
  have step := guard_step code vp (i := i+1) (by unfold Active at live; omega) live.1 val lim
  rw [← val]
  exact .step plus rfl step

theorem restore_steps (code : CodeAt im 0x1360 exitCode) (back : CodeAt im 0x1220 restoreCode)
    (pc : s.pc = 0x1220) (hi : i ≤ 2^25) (hj : j < 15)
    (ix : s.getReg .x25 = BitVec.ofNat 64 i) (lim : s.getReg .x26 = limit j) :
    Steps im s 7 7 ((restored s).setPC (guardPC i j)) := by
  have run : Steps im s 6 6 (restored s) := symRun_sound restore back s pc True.intro
  exact run.trans (guard_step code rfl hi hj ix lim)

theorem guard_cut {ready : Index}
    (ok : Active i j → ready i j (s.setPC 0x1238)) :
    Cut ready i j (s.setPC (guardPC i j)) := by
  unfold guardPC
  split
  · exact .inl (ok (by assumption))
  · exact .inr ⟨by assumption,rfl⟩

theorem reject (code : CodeAt im 0x1360 exitCode) (h : Hash)
    (s : MachineState) (pc : s.pc = 0x136c) : FixedSegment im h Done s 0 3 := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch im s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at code 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch im u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at code 4 _ rfl u up).trans rfl
  have endpc : (halt s).pc = 0x1374 := congrArg (· + 4) up
  have run : Steps im s 2 2 (halt s) := .step first rfl (.step second rfl (.refl _))
  have last : fetch im (halt s) = some (.base .ECALL) :=
    (CodeAt.fetch_at code 5 _ rfl _ endpc).trans rfl
  exact .steps run (.closed (.stop last rfl))

#print axioms guard_step
#print axioms skip_steps
#print axioms restore_steps
#print axioms guard_cut
#print axioms reject
end Alias29.U2752.LogCap
