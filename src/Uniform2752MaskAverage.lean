import Uniform2752FailureMask
import Uniform2752MachineTransfer
/-!
# FailureScope §5.1: average the law over ρ before the general theorem

`keys = do ρ ← ν; z ← original D; pure (ρ, z)` and `fail (ρ, sk, x) = mask L (W ρ) (sk, x)`.

* `joint_avg`: for any `ν`, base key `keys0` and family `bad ρ`, if `Joint keys0 (bad ρ) d k` holds for
  every ρ in the support of ν, then the product key satisfies `Joint` for `fun x => bad x.1 x.2`.
  By total probability, `Pr_keys[s ⊆ ·] · d^k = ∑ρ ν(ρ) (Pr[s ⊆ ·] · d^k) ≤ ∑ρ ν(ρ) ≤ 1`.
* `laws_avg`: the seven fields at once, `(∀ ρ ∈ support ν, Laws keys0 (fail ρ)) → Laws (avgKeys ν keys0) …`.
* `law_product`: at `keys0 = original D` and `fail ρ = mask L (W ρ)`, from per-ρ `Bounds L (W ρ)` via `law_mask`.
* `nu`: §5.1's ν, `installedDraw (fun ρ => pure ρ)`. `law_installed` is `law_product` at ν = nu.

NAMED INPUTS: `L` (layout, independent of ρ as §5.1 states), `W ρ` (§2.2's ρ-witnesses) and the per-ρ
`Bounds L (W ρ)` (§4's four local rows, still open).
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false

/-- The product key: draw ρ from ν, then the base key. -/
def avgKeys {R K0 : Type} (ν : ProbComp R) (keys0 : ProbComp K0) : ProbComp (R × K0) :=
  ν >>= fun ρ => keys0 >>= fun z => pure (ρ, z)

theorem probEvent_avg {R K0 : Type} (ν : ProbComp R) (keys0 : ProbComp K0) (q : R × K0 → Prop) :
    Pr[q | avgKeys ν keys0] = ∑' ρ, Pr[= ρ | ν] * Pr[fun z => q (ρ, z) | keys0] := by
  unfold avgKeys
  rw [probEvent_bind_eq_tsum]
  refine tsum_congr fun ρ => ?_
  congr 1
  rw [bind_pure_comp, probEvent_map]
  rfl

theorem joint_avg {R K0 A : Type} [Fintype A] (ν : ProbComp R) (keys0 : ProbComp K0)
    (bad : R → K0 → Finset A) {d k : ℕ} (h : ∀ ρ ∈ support ν, Joint keys0 (bad ρ) d k) :
    Joint (avgKeys ν keys0) (fun x => bad x.1 x.2) d k := by
  intro s hs
  rw [probEvent_avg, ← ENNReal.tsum_mul_right]
  calc ∑' ρ, Pr[= ρ | ν] * Pr[fun z => s ⊆ bad ρ z | keys0] * (d : ℝ≥0∞) ^ k
      ≤ ∑' ρ, Pr[= ρ | ν] * 1 := by
        refine ENNReal.tsum_le_tsum fun ρ => ?_
        rw [mul_assoc]
        by_cases hρ : ρ ∈ support ν
        · exact mul_le_mul' le_rfl (h ρ hρ s hs)
        · rw [probOutput_eq_zero_of_not_mem_support hρ, zero_mul, zero_mul]
    _ = ∑' ρ, Pr[= ρ | ν] := by simp
    _ ≤ 1 := tsum_probOutput_le_one

theorem laws_avg {R K0 : Type} (ν : ProbComp R) (keys0 : ProbComp K0) (fail : R → K0 → Failures)
    (h : ∀ ρ ∈ support ν, Laws keys0 (fail ρ)) :
    Laws (avgKeys ν keys0) (fun x => fail x.1 x.2) :=
  ⟨joint_avg ν keys0 (fun ρ z => (fail ρ z).leaf) fun ρ hρ => (h ρ hρ).h0,
   joint_avg ν keys0 (fun ρ z => (fail ρ z).branch) fun ρ hρ => (h ρ hρ).h1,
   joint_avg ν keys0 (fun ρ z => (fail ρ z).suffix) fun ρ hρ => (h ρ hρ).h2,
   joint_avg ν keys0 (fun ρ z => (fail ρ z).top) fun ρ hρ => (h ρ hρ).h3,
   joint_avg ν keys0 (fun ρ z => (fail ρ z).branch) fun ρ hρ => (h ρ hρ).h4,
   joint_avg ν keys0 (fun ρ z => (fail ρ z).suffix) fun ρ hρ => (h ρ hρ).h5,
   joint_avg ν keys0 (fun ρ z => (fail ρ z).top) fun ρ hρ => (h ρ hρ).h6⟩

variable {D : Finset Query}

/-- The fail of §5.1 on the product key. -/
def productFail {R : Type} (L : SecretKey → Layout D) (W : R → SecretKey → Witness D)
    (x : R × Seed D) : Failures :=
  mask L (W x.1) x.2

theorem law_product {R : Type} (ν : ProbComp R) (L : SecretKey → Layout D)
    (W : R → SecretKey → Witness D) (hb : ∀ ρ ∈ support ν, Bounds L (W ρ)) :
    Laws (avgKeys ν (original D)) (productFail L W) :=
  laws_avg ν (original D) (fun ρ => mask L (W ρ)) fun ρ hρ => law_mask L (W ρ) (hb ρ hρ)

/-- §5.1's ν: the installed coefficient table. -/
def nu : ProbComp Alias29.U2754.Images.RawTable :=
  Uniform2752.Machine.installedDraw (fun ρ => pure ρ)

/-- The per-ρ local bounds over the support of ν (named input). -/
abbrev NuBounds (L : SecretKey → Layout D)
    (W : Alias29.U2754.Images.RawTable → SecretKey → Witness D) :=
  ∀ ρ ∈ support nu, Bounds L (W ρ)

theorem law_installed (L : SecretKey → Layout D)
    (W : Alias29.U2754.Images.RawTable → SecretKey → Witness D) (hb : NuBounds L W) :
    Laws (avgKeys nu (original D)) (productFail L W) :=
  law_product nu L W hb

end
end Uniform2752.Reuse.Mask
