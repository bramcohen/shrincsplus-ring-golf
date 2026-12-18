import Uniform2754HighSourceOrbitPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (P : Prefix s f k t) (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)

theorem idleMass (he : e ∈ Joint.terms)
    (win : ∀ i : Fin 3,suitable P lag e.1 e.2.1 e.2.2 i.val (U i).stop) :
    (∏ i,aux (U i).stop) = 1/(2048:ℚ)^(3-used e) := by
  have h (i : Fin 3) : aux (U i).stop = if used e ≤ i.val then 1/2048 else 1 := by
    have b := win i
    cases a : (U i).stop with
    | none =>
      rw [a,suitable] at b
      exact (if_pos b).symm
    | some p =>
      obtain ⟨d,r⟩ := p
      rw [a,suitable] at b
      exact (if_neg (not_le.mpr b.1)).symm
  rw [Fin.prod_univ_three,h,h,h]
  have z := (copiesScale e he).1
  generalize used e=n at *
  interval_cases n <;> norm_num

theorem unscaled (he : e ∈ Joint.terms)
    (win : ∀ i : Fin 3,suitable P lag e.1 e.2.1 e.2.2 i.val (U i).stop) :
    (copies e:ℚ)*normalized P U T e.1 e.2.1 e.2.2 = ∑ g,bookedFee P U T g := by
  have z : (copies e:ℚ)*scale e.1 e.2.1 e.2.2=6*(2048:ℚ)^(3-used e) := by
    exact_mod_cast (copiesScale e he).2
  unfold normalized
  rw [actualSeats]
  simp_rw [actualOrder,idleMass P U he win]
  rw [←mul_sum,←mul_div_assoc,←mul_assoc,z]
  field_simp
#print axioms unscaled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
