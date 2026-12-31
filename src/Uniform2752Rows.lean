import Alias29ColumnJointKeys
namespace Uniform2752.Reuse
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.CodeW
open Alias29.Shortage Alias29.Shortage.Keys
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
structure Search (P : ℚ) (Ω ι : Type) [Fintype Ω] [Fintype ι] [DecidableEq ι] where
 failed : Ω × (ι → Ans) → Prop
 bound : pr failed ≤ (P : ℝ)
variable {D : Finset Query} {A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
structure Row (bad : (D → Ans) → Finset A) (P : ℚ) (a : A) (J Ω ι : Type) [Fintype Ω] [Fintype ι] [DecidableEq ι] where
 p : Placement D J
 parse : (J → Ans) ≃ Ω × (ι → Ans)
 search : (D → Ans) → Search P Ω ι
 keep : ∀ x v b, b ≠ a → b ∈ bad (p.install x v) → b ∈ bad x
 fail : ∀ x v, a ∈ bad (p.install x v) → (search x).failed (parse v)
variable {bad : (D → Ans) → Finset A} {a : A}
def Row.test {P : ℚ} (r : Row bad P a J Ω ι) {K : ℕ} (hPK : P * (K : ℚ) ≤ 1) :
    Test bad K a where
 J := J
 p := r.p
 other := r.keep
 one x := by
  have ht : umean (J → Ans) (fun v => if a ∈ bad (r.p.install x v) then 1 else 0) ≤ P := by
   apply (Rat.cast_le (K:=ℝ)).mp
   apply le_trans (b:=pr (fun v => a ∈ bad (r.p.install x v)))
   · rw [←bridgePr]
     apply le_of_eq
     congr 2
     funext v
     split_ifs <;> rfl
   exact (pr_mono (r.fail x)).trans ((pr_equiv r.parse (r.search x).failed).le.trans
    (r.search x).bound)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg K)) hPK
  convert ht using 2 <;> rfl
attribute [local irreducible] Row.test
#print axioms Uniform2752.Reuse.Row.test
end
end Uniform2752.Reuse
