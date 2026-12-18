import RootGuardCertEval
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
open ShrincsGolfCandidate.CodeW Finset _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def secondBound (n : ℕ) : ℚ := if n=1 then 7092/1020^3 else exactMean n
theorem bounded (n : ℕ) (h : n ≤ 27) :
    law n (fun r => r^2) ≤ secondBound n := by
  unfold secondBound
  split
  · subst n; exact lawOne.2.le
  · exact second n h

variable (i : Fin 31) (b : Fin (load i) → Front) (j : Fin 512)

theorem countBound : count i b j ≤ 27 := by
  have h : ∀ r : Fin 31, load r ≤ 27 := by decide +kernel
  have he := Fintype.card_le_of_injective (fun n : Active i b j => n.val) Subtype.val_injective
  rw [Fintype.card_fin] at he
  exact he.trans (h i)

theorem ownerFirst :
    umean (split i).A (fundsAt (split i) b j) = preMass i b j * exactMean (count i b j) := by
  rw [← actual _ (countBound i b j)]
  have h := singleOwner i b j id
  unfold law at h ⊢
  simp only [id_eq,umean_mul_left] at h ⊢
  exact h

theorem ownerSecond :
    umean (split i).A (fun x => (fundsAt (split i) b j x)^2) ≤
      (preMass i b j)^2 * secondBound (count i b j) := by
  rw [singleOwner i b j (fun r => r^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bounded _ (countBound i b j)) (sq_nonneg _))
  unfold law
  simp only [mul_pow,umean_mul_left,le_refl]

#print axioms ownerFirst
#print axioms ownerSecond
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
