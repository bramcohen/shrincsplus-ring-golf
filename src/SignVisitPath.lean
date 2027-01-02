import SignVisitData
import EvaluatedHashStep

/-! Restrict a continuation of a paid piece to states reached along
an actual prefix for the fixed HASH function. A closed piece provides
no endpoint. Weakening affects the budget but not the actual charge. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

inductive Path (h : Hash) (start : MachineState) : MachineState → Nat → Prop where
  | refl : Path h start start 0
  | steps {s t i o b} (pre : Path h start s b) (run : Steps image s i o t) :
      Path h start t b
  | hash {s b} (pre : Path h start s b)
      (op : fetch image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (ok : hashArgumentsValid s = true) :
      Path h start (writeHash s (h (hashInput s))) (b + (hashInput s).blocks)

variable {start s t : MachineState} {h : Hash} {b o limit spent : Nat}
    {post : MachineState → Prop}

theorem Path.execute (r : Path h start t b) :
    ∃ j c, ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+j) start) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge c b := by
  induction r with
  | refl =>
    refine ⟨0,0,fun fuel => ?_⟩
    simp [Execution.charge]
  | @steps s t i o b _ run ih =>
    obtain ⟨j,c,e⟩ := ih
    refine ⟨i+j,c+o,fun fuel => ?_⟩
    rw [← Nat.add_assoc, e, run.execute, evalWithAnswerFn_map, charge_charge, Nat.add_zero]
  | @hash s b _ op mode ok ih =>
    obtain ⟨j,c,e⟩ := ih
    refine ⟨1+j,c+ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks,fun fuel => ?_⟩
    rw [← Nat.add_assoc, e, evaluated_hash_step h fuel op mode ok, charge_charge]

def Endpoint (h : Hash) (start : MachineState) (limit : Nat) (post : MachineState → Prop)
    (t : MachineState) := post t ∧ ∃ i, i ≤ limit ∧ Path h start t i

theorem capture (r : FixedSegment image h post s b o) (p : Path h start s spent)
    (bound : spent+b ≤ limit) :
    FixedSegment image h (Endpoint h start limit post) s b o := by
  induction r generalizing spent with
  | next hp => exact .next ⟨hp,_,bound,p⟩
  | closed run => exact .closed run
  | steps run _ ih => exact .steps run (ih (p.steps run) bound)
  | hash op mode valid _ ih =>
    exact .hash op mode valid (ih (p.hash op mode valid) (by omega))
  | weaken _ hb ho ih => exact (ih p (by omega)).weaken hb ho

theorem reached (r : Piece image h post s b) :
    Piece image h (Endpoint h s b post) s b := by
  obtain ⟨o,run⟩ := r
  exact ⟨o,capture run .refl (by omega)⟩

end Alias29.U2752.Signer.Scan.VisitData
