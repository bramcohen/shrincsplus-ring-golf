import Uniform2754ImagesRefresh
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 35000
variable (D : Finset Query) (seed : BitVec 128)
    (covered : ∀ t : Tips, ∀ j,(rows t).ask j ∈ D)
    (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D)

abbrev Exposed := Wire.Table × Tapes
def expose (x : Input D) : Exposed :=
  (complete D reads x,readTapes D covered (leaves D seed x) (above D x))

variable {E : Type} (env : Input D → E)
    (hi : ∀ x z,env (reset D x z) = env x)
    (lo : ∀ x y,env (renew D reads x y) = env x)

include hi cover in
theorem isolate (F : E → Exposed → ℝ) :
    (𝔼 x,F (env x) (expose D seed covered reads x)) =
    𝔼 x, 𝔼 t,F (env x) (complete D reads x,t) := by
  refine Eq.trans (reset_law D (fun x => F (env x) (expose D seed covered reads x))).symm ?_
  rw [ex_prod]
  apply expect_congr rfl
  intro x _
  refine Eq.trans ?_ (read_law D covered (leaves D seed x)
    (fun t => F (env x) (complete D reads x,t)))
  apply expect_congr rfl
  intro z _
  have a := congrArg Prod.snd (early_reset seed D cover reads x z)
  have b : above D (reset D x z) = z :=
    funext fun i => Fair.fill_at (embed D) z x.1 i
  change complete D reads (reset D x z) = complete D reads x at a
  unfold expose
  rw [hi,a,stable,b]

include hi lo cover in
theorem condition (F : E → Exposed → ℝ) :
    (𝔼 x,F (env x) (expose D seed covered reads x)) = 𝔼 x, 𝔼 w,F (env x) w := by
  rw [isolate D seed covered cover reads env hi F]
  refine Eq.trans (renew_law D reads
    (fun x => 𝔼 t,F (env x) (complete D reads x,t))).symm ?_
  rw [ex_prod]
  apply expect_congr rfl
  intro x _
  conv_rhs => rw [ex_prod]
  refine Eq.trans ?_ (Fair.extend (V:=BitVec 256) forget
    (fun p => 𝔼 t,F (env x) (p,t)))
  apply expect_congr rfl
  intro y _
  rw [lo,renew_complete]
#print axioms condition
end
end Alias29.U2754.Images.Bank
