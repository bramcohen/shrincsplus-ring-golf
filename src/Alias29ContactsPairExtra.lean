import Alias29ContactsPairExtend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9600
variable {H : Type} [Fintype H] [DecidableEq H]
 (w : Path) (g : H → Status) (l : H → Option Bool)

theorem outerSafe (d : Bool) (t : Column) (m : Masks.Mask) : fixedAvoid d true t m=1 := by
  rw [←exactAvoid 0]
  have n : ¬Support ((pairSite 0 d true).val - (0:Site).val : ℤ) := by
    rintro ⟨a,u,k⟩
    cases d <;> norm_num [Geometry.same,pairSite] at k <;> omega
  have p (j : Site × Column) :
      Masks.perColumn (fun s => if s=pairSite 0 d true then 1 else 0) j *
      Masks.silent (realize j.1 j.2) (realize 0 t) m =
      Masks.perColumn (fun s => if s=pairSite 0 d true then 1 else 0) j := by
    by_cases e : j.1=pairSite 0 d true
    · rw [e,Masks.outside _ n,mul_one]
    simp [Masks.perColumn,e]
  simp_rw [p]
  rw [drawSum];simp

def source (j : H) := mixed w (filled w g) l j

theorem sourceNonneg (j : H) (x : Site × Column) : 0 ≤ draws (source w g l) j x := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  unfold source mixed
  cases l j
  · exact (validFilled w g j).pos _
  rw [endMass];split <;> norm_num

theorem sourceNorm (j : H) : ∑ x, draws (source w g l) j x=1 := by
  rw [draws,drawSum]
  unfold source mixed
  cases l j
  · exact (validFilled w g j).total
  simp [endMass]

theorem sourceMean (j : H) (t : Column) (m : Masks.Mask) :
    (∑ x, draws (source w g l) j x * Masks.silent (decode j x) (realize (w.site 44) t) m) =
      discount (w.dir 43) t m (g j) (l j) := by
  unfold draws decode source mixed
  cases l j with
  | none =>
    simp only [endMass,discount,filled]
    rw [←onePrice (w.site 44)]
    have e := Masks.one realize (fun _ _ => rfl) (realize (w.site 44) t) m
      (fill (w.site 44) (g j).live.toNat (g j).guardRate) (g j).guardRate (fillFlat ..)
    simpa only [show (realize (w.site 44) t).x=w.site 44 from rfl,fillCenter] using e
  | some o => exact exactAvoid (w.site 44) (w.dir 43) o t m

#print axioms sourceMean
#print axioms outerSafe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
