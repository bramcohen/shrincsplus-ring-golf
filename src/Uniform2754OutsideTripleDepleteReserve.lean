import Uniform2754OutsideTripleDepleteNear
import Uniform2754OutsideTripleRepairAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- The charge for all markers except the common parent is below 1.75
units. Do not inflate the cost of the common parent by the reserve. -/
def deepTokens := (denseCandidates 0 0).erase (0,0)

theorem denseRoot : (0,0) ∈ denseCandidates 0 0 := by
  refine denseMem.mpr ⟨(mem_tokens _).mpr ?_,?_,Or.inl rfl⟩ <;> decide +kernel

theorem deepUnits :
    (∑ e ∈ deepTokens, (denseFee (denseJump e) 1:ℚ)) * (30/2048) ≤
      (scale:ℚ)*(7/8192) := by
  have h := densePay 0 0 (by decide) le_rfl (by decide +kernel)
  rw [←sum_erase_add _ _ denseRoot] at h
  have z : denseFee (denseJump (0,0)) 1 = scale := by decide +kernel
  rw [z,add_mul] at h
  have suff : (denseFee 0 0:ℚ) ≤ (scale:ℚ)*(7/8192) + scale*(30/2048) := by decide +kernel
  exact le_of_add_le_add_right (h.trans suff)

def opening (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (e : Token) :=
  ∑ i : Fin n, mass W (densePending k t r (univ.erase i) [(e,i)] (denseJump e) 1)

theorem singletonPrice (nn : ∀ a, 0 ≤ W a) (P : DenseBudget k t r W)
    (e : Token) (he : e ∈ denseCandidates 0 0) :
    (scale:ℚ)*opening k t r W e ≤
      (denseFee (denseJump e) 1:ℚ)*((30/2048)*P.C []) := by
  obtain ⟨u,⟨l,g⟩,_⟩ := denseMem.mp he
  have lo : lower e < 512 := by
    change lower e < (0:ℤ)+37 at l
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.row .start e u lo) (Nat.cast_nonneg _))
  unfold opening
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  exact denseContinue nn P _ _ (.add .start hi u) g

theorem rootSplit (nn : ∀ a, 0 ≤ W a) (P : DenseBudget k t r W)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤
      (7/8192)*P.C [] + ∑ i : Fin n,mass W (realizes k t r [((0,0),i)]) := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have first : mass W (fun a => repair t k n a r) ≤
      mass W (densePending k t r univ [] 0 0) := by
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      have v : DenseNeeds k t r a univ 0 0 := by
        intro z _ u
        obtain ⟨e,mem,hit,i,a⟩ := denseCover h ht hn u
        exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,a⟩
      have hx : densePending k t r univ [] 0 0 a := ⟨by simp [realizes],v⟩
      rw [if_pos hx]
    exact ite_nonneg (nn a) le_rfl
  apply le_trans (first.trans (denseExpand nn univ [] 0 0 (by decide)))
  change (∑ e ∈ denseCandidates 0 0,opening k t r W e) ≤ _
  rw [←sum_erase_add _ _ denseRoot]
  apply add_le_add
  · apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
    rw [←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right deepUnits pos)
    rw [mul_sum,mul_assoc,sum_mul]
    exact sum_le_sum fun e he => singletonPrice nn P e (mem_erase.mp he).2
  unfold opening mass
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    rw [if_pos h.1]
  exact ite_nonneg (nn a) le_rfl

#print axioms rootSplit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
