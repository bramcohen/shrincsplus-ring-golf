import Uniform2754HighSourceOrderedEventOrdForestMomentBase
import Uniform2754HighSourceOrderedEventOrdRecurSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site) (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) ((ForestCert.rows h).bits s))
local notation "b" => Rows.bits (ForestCert.rows h)

include hp

theorem base_step (i : Fin 31) : (base h path).Step (i.val+10) := by
  have he : (fun c => env h i (c - cc (path (i.val+11)))) =
      Date.Recur.envelope i h (2*center h path (i.val+10)-2) (center h path (i.val+11)) :=
    funext (envelope_shift h path hp i)
  have ha := absolute_background h path hp i
  rw [he] at ha
  have hlo : 1 ≤ i.val+10 := by omega
  have hi : i.val+10 ≤ 45 := by omega
  have hs := sliceStep_K0_envelope i h (center h path (i.val+10)) (center h path (i.val+11))
    ha (root_image h path hlo hi) (alignment h path hp hlo)
  have hu : (6:ℝ) * (1438/100000) = (↑(8628/100000:ℚ):ℝ) := by norm_num
  have h1 : basePrice (i.val+10) = (kapF i.castSucc:ℝ) := basePrice_eq i.castSucc
  have h2 : basePrice (i.val+11) = (kapF i.succ:ℝ) := basePrice_eq i.succ
  simp only [Schedule.Step,base,show i.val+10+1 = i.val+11 by omega,h1,h2,hu]
  exact hs

theorem base_data : Data h path (base h path) where
  run := rfl
  hit := rfl
  price := basePrice_eq
  steps := by
    intro s lo hi
    obtain ⟨i,rfl⟩ : ∃ i : Fin 31, s = i.val+10 := ⟨⟨s-10,by omega⟩,by simp; omega⟩
    exact base_step h path hp i
  weight := fun _ => by change (6:ℝ) * (1438/100000) = (gasU:ℝ); norm_num [gasU]
  region := fun _ _ _ => rfl
  partner := fun _ _ _ => rfl
  orphan := fun _ _ _ => rfl
  root := fun _ _ _ => Subset.rfl

#print axioms base_data
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
