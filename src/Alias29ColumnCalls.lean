import Alias29ColumnKG
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false
open Alias29.Contest

structure Ready (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 7640#64
  hf : fetch Keygen.image s = some (.base .ECALL)
  zero : s.getReg .x5 = 0
  src : s.getReg .x10 = 4096
  len : s.getReg .x11 = 64
  dst : s.getReg .x12 = BitVec.ofNat 64 (16384+32*i)
  left : s.getReg .x13 = BitVec.ofNat 64 (12-i)
  slot : s.getReg .x16 = 4096

variable {s : MachineState} {i : Nat}
theorem Ready.valid (r : Ready i s) (hi : i ≤ 2) : hashArgumentsValid s = true := by
  apply hashArgumentsValid_of s 4096 _ 1 r.src r.len r.dst (by decide) (by decide) (by decide)
  all_goals interval_cases i <;> decide

def again (s : MachineState) (a : BitVec 256) := slot (back (writeHash s a))
theorem Ready.again (r : Ready i s) (hi : i ≤ 1) (a : BitVec 256) :
    (∃ c, Steps Keygen.image (writeHash s a) 6 c (KeyFloor.again s a)) ∧
      Ready (i+1) (KeyFloor.again s a) := by
  have t : (writeHash s a).pc = 7644#64 := by change s.pc+4 = _;rw [r.pc];rfl
  have hb := run_back _ t True.intro
  have u : (writeHash s a).getReg .x13 = BitVec.ofNat 64 (12-i) := r.left
  have v : (back (writeHash s a)).getReg .x16 = 4096#64 := r.slot
  have pc : (back (writeHash s a)).pc = 7636#64 := by
    simp only [back,Result.toState_pc,b_back.res,E.eval,BinOp.eval,CmpOp.eval,u]
    interval_cases i <;> decide
  have ok : b_slot.res.obligs (back (writeHash s a)) := by
    simp only [Result.obligs,b_slot.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,v]
    decide
  have hs := run_slot _ pc ok
  refine ⟨⟨_,hb.trans hs⟩,rfl,fetch_slot _ ok,r.zero,r.src,r.len,?_,?_,r.slot⟩
  · change s.getReg .x12 + 32#64 = _
    rw [r.dst]
    interval_cases i <;> decide
  · change s.getReg .x13 + 18446744073709551615#64 = _
    rw [r.left]
    interval_cases i <;> decide

theorem Ready.floor (r : Ready 0 s) (h : Hash) (n : Nat) :
    3 ≤ calls h (execute Keygen.image (n + 15) s) := by
  obtain ⟨⟨_,a⟩,u⟩ := r.again (by decide) (h (hashInput s))
  obtain ⟨⟨_,b⟩,v⟩ := u.again (by decide) (h (hashInput (KeyFloor.again s (h (hashInput s)))))
  rw [execute_hash (n+14) r.hf r.zero (r.valid (by decide)),calls_bind,calls_query,calls_map]
  change 3 ≤ 1 + calls h (execute Keygen.image (n+14) (writeHash s (h (hashInput s))))
  rw [a.execute (n+8),calls_map,execute_hash (n+7) u.hf u.zero (u.valid (by decide)),calls_bind,calls_query,calls_map]
  let w := KeyFloor.again s (h (hashInput s))
  change 3 ≤ 1 + (1 + calls h (execute Keygen.image (n+7) (writeHash w (h (hashInput w)))))
  rw [b.execute (n+1),calls_map,execute_hash n v.hf v.zero (v.valid (by decide)),calls_bind,calls_query]
  omega
#print axioms Ready.floor
end Alias29.Images.KeyFloor
