import Uniform2754HighSourceOrbitPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
section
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

theorem avgSeries {X I : Type} [Fintype X] [Fintype I] (a : I → X → ℚ) :
    avg (fun x => ∑ i,a i x) = ∑ i,avg (a i) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem avgMultiple {X : Type} [Fintype X] (r : ℚ) (a : X → ℚ) :
    avg (fun x => r*a x) = r*avg a := by
  unfold avg
  rw [←mul_sum,mul_div_assoc]

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

def offer (a : Fin c.count) (g : Fin 6) (x : Bucket 3) :=
  c.w a * Masks.ind (booked c.P (c.L a) (c.A a) g x)

theorem offerNN (a : Fin c.count) (g : Fin 6) (x : Bucket 3) : 0 ≤ offer c a g x := by
  apply mul_nonneg (c.nn a)
  unfold Masks.ind
  split <;> norm_num

theorem fullAverage (he : e ∈ Joint.terms) :
    avg (fun x => ∑ g,∑ a,offer c a g x) = (copies e:ℚ)*c.actual := by
  rw [show (fun x => ∑ g,∑ a,offer c a g x)=(fun x => ∑ a,∑ g,offer c a g x) from
    funext fun _ => sum_comm,avgSeries (fun a x => ∑ g,offer c a g x),Choices.actual,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [avgSeries (fun g x => offer c a g x),mul_left_comm,unscaled c.P (c.L a) (c.A a) he
    (c.windows a),mul_sum]
  exact sum_congr rfl fun g _ => avgMultiple _ _
#print axioms fullAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
