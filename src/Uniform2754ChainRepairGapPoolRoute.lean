import Uniform2754ChainRepairGapLoadRoute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


theorem Grouped.linear_scale (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n : ℕ) (W : ℕ → ℚ) (r : ℚ) :
    Grouped.linear C t B m p n (fun h => r*W h) = r * Grouped.linear C t B m p n W := by
  unfold Grouped.linear
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  have e (S : Finset ℕ) (C D : ℕ → ℚ) :
      (∑ b ∈ S,C b*(r*W b)/D b) = r*(∑ b ∈ S,C b*W b/D b) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  rw [e]
  ring

namespace Forest
theorem RoutedTicket.scale {i : Fin 63} {j l : ℕ} {hj : j<26} {w : WindowPlan j i}
    {hw : w.depth ≤ 11} {M N : ℕ → ℚ} {q r y : ℚ}
    (ticket : RoutedTicket n k hj w hw M q) (nn : 0≤r)
    (bound : ∀ h ≤ n,N h ≤ r*M h) (ceiling : r*q ≤ y) :
    Menu n k hj w hw l N y := by
  obtain ⟨B,m,v,u,D,o,R,Z,W,cert,cut,route,start,stop,hd,ho,hr,zero,roll,tiles,bill⟩ := ticket
  refine .inr ⟨B,m,v,u,D,o,r*R,Z,fun h => r*W h,cert,cut,route,start,stop,hd,ho,
    mul_nonneg nn hr,zero,?_,?_,?_⟩
  · intro h e
    rw [mul_assoc]
    exact (bound h e).trans (mul_le_mul_of_nonneg_left (roll h e) nn)
  · intro h e ne
    obtain ⟨T,x,ex,hx,nz,b⟩ := tiles h e ne
    refine ⟨T,x,ex,hx,nz,?_⟩
    rw [mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left b nn
  rw [Grouped.linear_scale]
  refine (mul_le_mul_of_nonneg_left bill nn).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ceiling (pow_nonneg (zero_le_one.trans hd) _)
#print axioms RoutedTicket.scale
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
