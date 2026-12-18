import Uniform2754HighSourceOrbitCarrier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
open Finset Contacts Batch PriorMask.Last
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option linter.constructorNameAsVariable false
def chance (t : ℕ) : ℚ := 1 / 2^(8-t)

private theorem rawMass {A : Type} [Fintype A] (P : A → Prop) :
    avg (fun x => Masks.ind (P x)) = ((univ.filter P).card:ℚ) / Fintype.card A := by
  simp [avg,Masks.ind]
private theorem maskMass {A : Type} [Fintype A] (P : A → Prop) [s : DecidablePred P] :
    avg (fun x => Masks.ind (P x)) = ((univ.filter P).card:ℚ) / Fintype.card A := by
  rw [Subsingleton.elim s (Classical.decPred P)]
  exact rawMass P

private theorem eitherMass {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    avg (fun x => Masks.ind (¬ P x)) = 1 - avg (fun x => Masks.ind (P x)) := by
  rw [eq_sub_iff_add_eq,avg,avg,←add_div,←sum_add_distrib]
  have h (x : A) : Masks.ind (¬P x) + Masks.ind (P x) = 1 := by
    by_cases e : P x <;> simp [Masks.ind,e]
  simp only [h]
  exact avgConst (A:=A) 1

variable {p : Ticket → Path} {k : Fin 3} {y : Ticket} {t : ℕ}
    (h : Seeded p (Event.path k y) t) (v : Slot)
include h
theorem centerMass : avg (fun x => Masks.ind (centered p (Event.path k y) x)) = chance t := by
  have d : (0:ℚ)<Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  rw [maskMass,chance,div_eq_div_iff d.ne' (by positivity),one_mul]
  exact_mod_cast centeredCount h

theorem otherMass : avg (fun x => Masks.ind (¬centered p (Event.path k y) x)) = 1-chance t := by
  rw [eitherMass,centerMass h]

theorem carrierMass (lo : 8≤v.t) (hi : v.t≤44) (good : PriorMask.Last.target k y v) :
    avg (fun x => Masks.ind (¬centered p (Event.path k y) x ∧ (p x).site v.t=v.u)) ≤
    (1-chance t) * (2/2048) := by
  rw [←otherMass h,maskMass,maskMass,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (2:ℚ)/2048=1/1024 by norm_num,←mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]
  have cast (a b : ℕ) (e : a*1024≤b) : (a:ℚ)*1024≤(b:ℚ) := by exact_mod_cast e
  exact cast _ _ (carrierCount h v lo hi good)
#print axioms carrierMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
