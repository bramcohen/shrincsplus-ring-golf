import Uniform2754RimArithmeticScaleFront
import Uniform2754RimArithmeticColumn
import Uniform2754RimArithmeticEndCenter

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

private def selectionKey (s : List Bool) : ℕ :=
  s.foldl (fun n b => n*2 + b.toNat) 0

private def projectedCost : Pool.Hist (List Bool) :=
  Pool.costPatterns.map fun z => (bits z.1, z.2)

theorem costCancellation : Pool.compress selectionKey projectedCost = [] := by decide +kernel

/-- Every signed cost sum vanishes separately for each selection mask.
The side and target availability fields need not be inspected. -/
theorem cost_bits_eq (g : List Bool → ℤ) :
    Pool.eval Pool.costPatterns (fun p => g (bits p)) = 0 := by
  have e := Pool.eval_compress selectionKey projectedCost g
  rw [costCancellation, Pool.eval_nil] at e
  simpa only [projectedCost, Pool.eval, List.map_map, Function.comp_def] using e.symm

theorem mass_bits_eq (g : List Bool → ℤ) :
    selections 4 g = Pool.eval Pool.massPatterns (fun p => g (bits p)) := by
  have e := Pool.front_early (fun p _ => g (bits p)) (fun _ => 0)
  have z := cost_bits_eq (fun _ => 0)
  simp only [Pool.front,z,add_zero,mul_zero,run_bits] at e
  exact e.symm

def costPacked (_c _i : ℕ) : ℤ := 0

theorem cost_kernel_zero (c i : ℕ) :
    Pool.eval Pool.costPatterns (fun p => (kernel p c 0 i : ℤ)) = 0 := by
  simpa only [kernel_bits] using cost_bits_eq (fun s => (kernel (blank s) c 0 i : ℤ))

theorem costPacked_eq (c i : ℕ) (_hc : c ≤ 78) :
    costPacked c i = Pool.eval Pool.costPatterns (fun p => (kernel p c 0 i : ℤ)) :=
  (cost_kernel_zero c i).symm

theorem massPacked_eq (c i : ℕ) (hc : c ≤ 78) :
    centerPacked c i = Pool.eval Pool.massPatterns (fun p => (kernel p c 0 i : ℤ)) := by
  rw [centerPacked_eq c i hc, centerKernel, mass_bits_eq]
  simp only [kernel_bits]

#print axioms costCancellation
#print axioms costPacked_eq
#print axioms massPacked_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
