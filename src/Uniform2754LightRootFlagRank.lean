import Uniform2754LightRootFlagOne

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
  have h1 : ((Setup.age s.u 0).1^(s.q-((l-n)+i+0)) - 1) /
      (Setup.age s.u 0).1^(s.q-((l-n)+i+0)) = 0 := by
    by_cases hd : (Setup.age s.u 0).1^(s.q-((l-n)+i+0)) = 0
    · rw [hd]; rfl
    · exact Nat.div_eq_of_lt (by omega)
  simp [h1]

theorem accumulate_flag_one (s : Setup) (l i m : Nat) :
    accumulate (fun n => rootTerm s l i 1 n) m = 0 := by
  unfold accumulate
  simp [rootTerm_flag_one]

/-- With the stream's `Packet.fee l 0 = 0` (`Stream.feeZero`, for `l < 10`) as hypothesis, the fast root rank is zero at flag one. -/
theorem rank0Fast_flag_one (s : Setup) (l i g G : Nat) (hfee : Packet.fee l 0 = 0) :
    rank0Fast s l i g 1 G = 0 := by
  unfold rank0Fast
  by_cases h : g = 0 ∧ G = 0
  · rw [if_pos h, accumulate_flag_one, hfee]
  · rw [if_neg h]

#print axioms rootTerm_flag_one
#print axioms rank0Fast_flag_one
#print axioms accumulate_flag_one
end WarmCore.Intake.Light
