import Uniform2754HighSourceOrbitAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

def funded (x : Bucket 3) (r : ℚ) :=
  r ≤ 0 ∨ ∃ g : Fin 6, ∀ h ∈ orbit e g,∃ a : Fin c.count,
    r ≤ c.w a ∧ booked c.P (c.L a) (c.A a) h x

theorem supports (he : e ∈ Joint.terms) (x : Bucket 3) (r : ℚ)
    (p : funded c x r) :
    (copies e:ℚ)*r ≤ ∑ g,∑ a,offer c a g x := by
  rcases p with h|⟨g,u⟩
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      (sum_nonneg fun g _ => sum_nonneg fun a _ => offerNN c a g x)
  rw [←orbitSize e he g,←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit e g))
    (fun i _ _ => sum_nonneg fun a _ => offerNN c a i x))
  apply sum_le_sum
  intro i hi
  obtain ⟨a,h,b⟩ := u i hi
  apply le_trans _ (single_le_sum (f:=fun z => offer c z i x)
    (fun z _ => offerNN c z i x) (mem_univ a))
  simpa only [offer,Masks.ind,if_pos b,mul_one] using h

theorem coveredActual (he : e ∈ Joint.terms) (w : Bucket 3 → ℚ)
    (h : ∀ x, funded c x (w x)) : avg w ≤ c.actual := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<copies e by exact_mod_cast copiesPos e)
  rw [←avgMultiple,←fullAverage c he]
  exact avgMono fun x => supports c he x _ (h x)
#print axioms coveredActual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
