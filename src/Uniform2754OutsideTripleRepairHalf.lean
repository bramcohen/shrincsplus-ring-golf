import Uniform2754OutsideTripleRepairHalfTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000

theorem halfStep (b : ℕ) (s : Bool) (hb : b < 12) :
    (∑ e ∈ candidates b s, (halfFee (keep b e) (jump e):ℚ)) * (30/2048) ≤ halfFee s b := by
  have z := halfTable ⟨b,hb⟩ s
  change 30 * (tokens.map (halfDue b s)).sum ≤ 2048 * halfFee s b at z
  have h := (Nat.mul_le_mul_left 30 (sumList tokens (halfDue b s))).trans z
  unfold halfDue at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2048),mul_comm _ 30,mul_comm _ 2048]
  unfold candidates
  exact_mod_cast h

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem halfStart {lo hi : ℕ} (nn : ∀ a, 0 ≤ W a) (P : Band k t r W lo hi)
    (ht : t < 44) (hn : n ≤ 28)
    (x : (scale:ℚ)*mass W (pending k t r univ [] lo false) ≤
      ((scale:ℚ)*(24274/1000000))*P.C []) :
    mass W (fun a => repair t k n a r) ≤ (24274/1000000)*P.C [] := by
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
  rw [←mul_assoc]
  refine le_trans ?_ x
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have v : Needs k t r a univ lo false := by
      intro z _ u
      obtain ⟨e,mem,hit,i,a⟩ := cover h ht hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,a⟩
    have hx : pending k t r univ [] lo false a := ⟨by simp [realizes],v⟩
    rw [if_pos hx]
  exact ite_nonneg (nn a) le_rfl

theorem near (nn : ∀ a, 0 ≤ W a) (P : Band k t r W 0 12)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (24274/1000000)*P.C [] := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have price : (halfFee false 0:ℚ) ≤ (scale:ℚ)*(24274/1000000) := by decide +kernel
  have x := continueBand (show 12 ≤ 24 by decide) nn P halfFee halfDone halfStep 0 false .start le_rfl
  exact halfStart nn P ht hn (x.trans (mul_le_mul_of_nonneg_right price pos))

theorem rightHalf (nn : ∀ a, 0 ≤ W a) (P : Band k t r W 12 24)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (24274/1000000)*P.C [] := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have price : (fee false 12:ℚ) ≤ (scale:ℚ)*(24274/1000000) := by decide +kernel
  have x := continueBand le_rfl nn P fee (fun s _ h => done s h) payStep 12 false .start le_rfl
  exact halfStart nn P ht hn (x.trans (mul_le_mul_of_nonneg_right price pos))

theorem half {lo hi : ℕ} (nn : ∀ a, 0 ≤ W a) (P : Band k t r W lo hi)
    (side : (lo=0 ∧ hi=12) ∨ (lo=12 ∧ hi=24)) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (24274/1000000)*P.C [] := by
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · subst lo hi
    exact near nn P ht hn
  · subst lo hi
    exact rightHalf nn P ht hn

#print axioms half
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
