import Uniform2754LightRootFlagOne
import Uniform2754ChainWarmProofTraceStreamSupport

/-! UNTESTED. Consequence of `root_flag_one` for the fast rank of the root: every `rootTerm` with flag `F = 1` vanishes, so
`rank0Fast` is zero at `F = 1` for `l < 10`. A consumer of `rank0Fast_eq` can skip the flag-one rows. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

theorem rootTerm_flag_one (s : Setup) (l i n : Nat) : rootTerm s l i 1 n = 0 := by
  unfold rootTerm
  rw [start_flag_one]
  have h0 : Bits.part 1024 (0 *
      ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*large)^(s.q-((l-n)+i))) n = 0 := by
    simp [Bits.part]
  rw [h0]
  have hdiv : ∀ a : Nat, (a - 1) / a = 0 := by
    intro a
    by_cases hd : a = 0
    · simp [hd]
    · exact Nat.div_eq_of_lt (by omega)
  simp [hdiv]

theorem accumulate_flag_one (s : Setup) (l i m : Nat) :
    accumulate (fun n => rootTerm s l i 1 n) m = 0 := by
  have hf : (fun n => rootTerm s l i 1 n) = fun _ => 0 := funext (rootTerm_flag_one s l i)
  rw [hf]
  induction m with
  | zero => simp [accumulate]
  | succ j ih => simp [accumulate, ih]

/-- With the stream's `Packet.fee l 0 = 0` (`Stream.feeZero`, for `l < 10`) as hypothesis, the fast root rank is zero at flag one. -/
theorem rank0Fast_flag_one (s : Setup) (l i g G : Nat) (hfee : Packet.fee l 0 = 0) :
    rank0Fast s l i g 1 G = 0 := by
  unfold rank0Fast
  by_cases h : g = 0 ∧ G = 0
  · rw [if_pos h, accumulate_flag_one, hfee]
  · rw [if_neg h]

/-- The rank of the root state vanishes at flag one on the ten-layer rows. -/
theorem rank_root_flag_one (s : Setup) (l i g G : Nat) (e : l < 10) :
    s.rank 0 (s.state 0) l i g 1 G = 0 := by
  rw [← rank0Fast_eq s l i g 1 G e]
  exact rank0Fast_flag_one s l i g G (Stream.feeZero l e)

#print axioms rank_root_flag_one
#print axioms rootTerm_flag_one
#print axioms rank0Fast_flag_one
#print axioms accumulate_flag_one
end WarmCore.Intake.Light
