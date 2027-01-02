import SignLogCapMomentTopTrace2752
import Top2752KeygenTieFull

/-! The installed keygen reads the entire ordered top tree before finalization. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem keygen_calls_split (sk : SecretKey) (h : Hash) :
    ∃ tail : List Query,
      calls h (Riscv.execute (images2752.image .keygen) CYCLE_LIMIT
        (initialState images2752 .keygen sk)) = calls h (topTree sk) ++ tail := by
  have path := KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk)
  rw [Signer.HT3Marks.Ordered.simCalls (path.sim (KeygenTie.tie_fits sk)) h]
  unfold Keygen.Plan.tagged
  rw [calls_bind]
  refine ⟨_, ?_⟩
  congr 1
  rw [KeygenTie.model, map_eq_bind_pure_comp, calls_bind, Function.comp_apply,
    calls_pure, List.append_nil]
  rfl

theorem topCall_mem_keygen (sk : SecretKey) (m : Message) (h : Hash) {q : Query}
    (hq : q ∈ calls h (BootProof.topCall sk m)) :
    q ∈ calls h (Riscv.execute (images2752.image .keygen) CYCLE_LIMIT
      (initialState images2752 .keygen sk)) := by
  obtain ⟨tail, eq⟩ := keygen_calls_split sk h
  rw [topCall_calls_eq] at hq
  rw [eq]
  exact List.mem_append.mpr (.inl hq)

#print axioms keygen_calls_split
#print axioms topCall_mem_keygen
end Alias29.U2752.LogCap.Price
