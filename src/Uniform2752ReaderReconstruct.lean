import Uniform2752SecurityImages2752

/-! Recover the failure mask from the exposed row decisions. The
congruence of each row eliminates the existential over completions.
No private cell values are needed by the reconstruction. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.RowsPremise
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open ShrincsGolf (Query SecretKey)
open OracleComp OracleComp.EvalDist Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {D : Finset Query}
    {Ut : RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))}
    {Us : RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))}
    {Ub : RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))}
    {Uo : RawTable → SecretKey → OwnerRow (layoutDeep D)}
    (r : RowsPremise D Ut Us Ub Uo)

def reconstruct (b : r.B₀) : Failures where
  leaf := univ.filter fun p =>
    (¬ r.bb b p.2 ∧ ¬ r.bs b p.2.2 ∧ ¬ r.bt b p.2.2.2) ∧ r.bo b p
  branch := univ.filter (r.bb b)
  suffix := univ.filter (r.bs b)
  top := univ.filter (r.bt b)

theorem exact_mask (z : RawTable × Experiment.Seed D) :
    productFail (L2752 D) (W2752 Ut Us Ub Uo) z = r.reconstruct (r.record z) := by
  obtain ⟨ρ,sk,x⟩ := z
  unfold productFail mask L2752 W2752 reconstruct
  dsimp only
  congr 1
  · apply Finset.ext
    intro p
    rw [mem_leafField, mem_filter, and_iff_right (mem_univ _),
      r.rec_branch, r.rec_suffix, r.rec_top, r.rec_owner]
  · apply Finset.ext
    intro b
    rw [wfull, mem_field_branch, mem_filter, and_iff_right (mem_univ _), r.rec_branch]
  · apply Finset.ext
    intro s
    rw [wfull, mem_field_suffix, mem_filter, and_iff_right (mem_univ _), r.rec_suffix]
  · apply Finset.ext
    intro t
    rw [wfull, mem_field_top, mem_filter, and_iff_right (mem_univ _), r.rec_top]

theorem supported (z) (hz : z ∈ support r.joint) :
    productFail (L2752 D) (W2752 Ut Us Ub Uo) z.1 = r.reconstruct (r.keep z.2) := by
  rw [r.exact_mask, r.rec_keep z hz]

theorem exposed (z z') (hz : z ∈ support r.joint) (hz' : z' ∈ support r.joint)
    (e : z.2 = z'.2) :
    let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
    F z.1 = F z'.1 ∧ (usable (F z.1) ↔ usable (F z'.1)) ∧
      (strong (F z.1) ↔ strong (F z'.1)) := by
  dsimp only
  rw [r.supported z hz, r.supported z' hz', e]
  exact ⟨rfl,Iff.rfl,Iff.rfl⟩

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.RowsPremise
