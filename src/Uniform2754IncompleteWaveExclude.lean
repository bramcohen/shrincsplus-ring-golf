import Uniform2754IncompleteWaveGrant
import Uniform2754IncompleteWaveLevel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
theorem exclusionLe {J : ℕ} (last : J ≤ 8) (h q b extra : ℕ)
    (level : Fin n → ℕ) (A : Finset (Fin n)) (small : n ≤ q) (used : Aᶜ.card ≤ b)
    (limit : ∀ a ∉ A, widthAt h (level a) ≤ stretch h * (grantEach J + extra)) :
    ∑ a, widthAt h (level a) ≤
      stretch h * (q * grantEach J + b * extra + ∑ a ∈ A, net J (level a)) := by
  let charge := fun a => if a ∈ A then net J (level a) else extra
  have point (a : Fin n) :
      widthAt h (level a) ≤ stretch h * (grantEach J + charge a) := by
    unfold charge
    split
    · exact grantLe last h _
    next out => exact limit a out
  have total : ∑ a, charge a = ∑ a ∈ A, net J (level a) + Aᶜ.card * extra := by
    rw [←sum_add_sum_compl A]
    have av : ∀ a ∈ A, charge a = net J (level a) := fun a m => if_pos m
    have out : ∀ a ∈ Aᶜ, charge a = extra := fun a m => if_neg (mem_compl.mp m)
    rw [sum_congr rfl av,sum_congr rfl out,sum_const,smul_eq_mul]
  refine le_trans (sum_le_sum fun a _ => point a) ?_
  rw [←mul_sum,sum_add_distrib,total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  apply Nat.mul_le_mul_left
  have a := Nat.mul_le_mul_right (grantEach J) small
  have c := Nat.mul_le_mul_right extra used
  omega

#print axioms exclusionLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
