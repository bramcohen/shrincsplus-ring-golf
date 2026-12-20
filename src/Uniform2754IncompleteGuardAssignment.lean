import Uniform2754IncompleteGuardFees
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
namespace GuardTile
open _root_.Uniform2754.IncompleteRows (Roots)
variable {s u : Finset (Fin n)} {e : Shape n}

theorem chargeNN (R : Roots) (a h r : ℕ) : 0 ≤ charge R a h r := by
  have nn := amountNN R a r
  unfold charge
  positivity

theorem branchBill (k : Fin 3) (m : e ∈ inventory 44 s) (b : s → Bool) :
    ((1:ℚ)/4)^s.card * (probability (fun d => earliest k 44 s d e) / 4) ≤
      bill (encode s ⟨e,b⟩) := by
  have a : ∀ i, active ((encode s ⟨e,b⟩).2 i).1 :=
    fun i => tileActive ((admissible m).2.1 i.val i.property) _
  refine le_trans ?_ (billAt _ a)
  rw [Fintype.card_coe]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (rankBound k s e b) (by norm_num)) (by positivity)

theorem oneRole (R : Roots) (k : Fin 3) (ht : t ≤ 28) (sub : u ⊆ s) (m : e ∈ inventory 44 s) :
    roleWeight R k 44 (t+11) u s e ≤
      (∑ b ∈ branches s e, bill (encode s ⟨e,b⟩)) * charge R (t+22-44) s.card u.card := by
  have h := sum_le_sum (s:=branches s e) fun b _ => branchBill k m b
  rw [sum_const,nsmul_eq_mul] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (chargeNN _ _ _ _))
  have len : e.1.length = 2 := (admissible m).1
  simp only [roleWeight,selected44]
  rw [len,mul_assoc (1 / _ : ℚ)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (allFees R ht sub m) (by positivity : 0 ≤ (1:ℚ)/2^2))
      (probNN _)) ?_
  exact le_of_eq (by ring)

theorem assignment (R : Roots) (k : Fin 3) (ht : t ≤ 28) (sub : u ⊆ s) :
    (assigned R k 44 (t+11) u s : ℚ) ≤ pool (↥s) * charge R (t+22-44) s.card u.card := by
  change (∑ e ∈ inventory 44 s, roleWeight R k 44 (t+11) u s e) ≤ _
  refine (sum_le_sum fun e m => oneRole R k ht sub m).trans ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (payExpansion s) (chargeNN _ _ _ _)

#print axioms assignment
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
