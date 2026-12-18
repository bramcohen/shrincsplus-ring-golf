import Alias29ContactsPairReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable (u b q k : ℕ) (n : Bool → ℕ) (m : Mask) (f : Fin 4 → Bool) (v : Bool)
  (d : Mask) (t : Quad) (X : ℚ)

theorem singleList (l : Role) (g : Status) (o : Option Bool) :
    single u b f l g o v t X = ((offers g u b f l).map (slice b g o v t X)).sum := by
  unfold single
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  change ((List.finRange (offers g u b f l).length).map
      ((slice b g o v t X) ∘ (offers g u b f l).get)).sum = _
  rw [←List.map_map,List.map_get_finRange]

theorem darkPass (z : Fin (radix b)) : offerAt b (Run.dark.atom 1) z ≤ t := by
  intro i
  simp [offerAt,Run.atom,Paths.select,show 4≠i.val by omega]

theorem idlePrice : single u b f none .pending none v t X = (radix b:ℚ) := by
  let h := slice b .pending none v t X
  have hs : h (.plain .dark) = radix b := by
    simp [h,slice,raw,band,Choice.shape,Choice.run,darkPass,Masks.ind,Choice.radius,
      basePrice,singleStay,Run.wide]
  have hz (s : Bool) :
      (((activeRuns (starts u b) s).map Choice.plain).map h).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,_,hri⟩ := List.mem_flatMap.mp hr
    have ne : r ≠ .dark := by
      intro e;subst r;simp [inRuns] at hri
    simp [h,slice,raw,band,Status.live,Choice.shape,ne]
  rw [singleList]
  change (((Run.dark :: (activeRuns (starts u b) false ++ activeRuns (starts u b) true)).map
    Choice.plain).map h).sum = _
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,hz,hs,add_zero]

def populationSize (k : ℕ) (n : Bool → ℕ) := k+n false+n true
theorem matrixDrop (R : ℕ) (g : populationSize k n ≤ q) :
    matrixPower u b q k n m f v d R =
      ((16:ℚ)*radix b)^(q-populationSize k n) *
      matrixPower u b (populationSize k n) k n m f v d R := by
  have y : q-n false-n true-k = q-populationSize k n := by unfold populationSize;omega
  have z : populationSize k n-n false-n true-k=0 := by unfold populationSize;omega
  have s : (16:ℚ)^q = 16^(q-populationSize k n)*16^populationSize k n := by
    rw [←pow_add,Nat.sub_add_cancel g]
  simp only [matrixPower,tallyProduct,stripeProduct,idlePrice,y,z,pow_zero,mul_one,s,mul_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
#print axioms matrixDrop
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
