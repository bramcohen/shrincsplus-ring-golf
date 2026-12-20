import Uniform2754IncompleteGuardExpand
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
variable {s u : Finset (Fin n)} {e : Shape n} {v : Role}

def branchRate (v : Role) := ((choicesAt v).card : ℚ) / 4 / 2048

theorem fee44 (ok : allowed 44 v) (ht : t ≤ 28) :
    fee (t+11) (44+v.lag) v.bits =
    branchRate v * 2^(t+22-44-v.lag) := by
  unfold fee base branchRate
  rw [show 11-(44+v.lag-(t+11))=t+22-44-v.lag by omega]
  rcases cases44 ok with ⟨l,_,h⟩ | ⟨l,_,h⟩ <;>
    rw [h,choicesAt,l] <;> norm_num <;> ring

theorem firstUnmarked (ok : allowed 44 v) (ht : t ≤ 28) :
    fee (t+11) (44+v.lag) v.bits ≤ branchRate v * 2^(t+22-44) := by
  rw [fee44 ok ht]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (by unfold branchRate; positivity)

theorem firstMarked (R : Roots) (r : ℕ) (ok : allowed 44 v) (ht : t ≤ 28) :
    fee (t+11) (44+v.lag) v.bits * lagPrice R r (t+22-44) v.lag ≤
      branchRate v * amount R (t+22-44) r := by
  rw [fee44 ok ht,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold branchRate; positivity)
  rcases cases44 ok with ⟨l,_,_⟩ | ⟨l,_,_⟩
  · rw [l,Nat.sub_zero]
    exact le_max_left _ _
  rw [l]
  exact le_max_right _ _

theorem branchCard (s : Finset (Fin n)) (e : Shape n) :
    ((branches s e).card : ℚ) = ∏ i ∈ s, ((choicesAt (e.2 i)).card : ℚ) := by
  rw [branches,Fintype.card_piFinset,Nat.cast_prod,prod_subtype s (fun i => Iff.rfl)]

theorem allFees (R : Roots) (ht : t ≤ 28) (sub : u ⊆ s) (m : e ∈ inventory 44 s) :
    (∏ i ∈ s, fee (t+11) (44+(e.2 i).lag) (e.2 i).bits) *
      (∏ i ∈ u, lagPrice R u.card (t+22-44) (e.2 i).lag) ≤
    ((branches s e).card : ℚ) * ((1:ℚ)/4)^s.card * charge R (t+22-44) s.card u.card := by
  let f := fun i => fee (t+11) (44+(e.2 i).lag) (e.2 i).bits
  let w := fun i => lagPrice R u.card (t+22-44) (e.2 i).lag
  let c := fun i => branchRate (e.2 i)
  have a := (admissible m).2.1
  change (∏ i ∈ s, f i) * (∏ i ∈ u, w i) ≤ _
  rw [←prod_sdiff sub,mul_assoc,←prod_mul_distrib]
  refine le_trans (b:=(∏ i ∈ s \ u, c i * 2^(t+22-44)) *
    (∏ i ∈ u, c i * amount R (t+22-44) u.card)) ?_ ?_
  · apply mul_le_mul
    · exact prod_le_prod (fun i _ => by unfold f fee base; positivity)
        (fun i hi => firstUnmarked (a i (mem_sdiff.mp hi).1) ht)
    · exact prod_le_prod (fun i _ => by unfold f fee base w lagPrice; positivity)
        (fun i hi => firstMarked _ _ (a i (sub hi)) ht)
    · exact prod_nonneg fun i _ => by unfold f fee base w lagPrice; positivity
    exact prod_nonneg fun i _ => by unfold c branchRate; positivity
  rw [prod_mul_distrib,prod_mul_distrib,mul_mul_mul_comm,prod_sdiff sub,prod_const,
    prod_const,card_sdiff_of_subset sub,branchCard]
  unfold c branchRate charge
  rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,pow_mul,div_pow,one_pow]
  norm_num
  exact le_of_eq (by ring)

#print axioms allFees
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
