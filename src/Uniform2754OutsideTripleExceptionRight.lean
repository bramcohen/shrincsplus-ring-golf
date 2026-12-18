import Uniform2754OutsideTripleFiveLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem syntheticRight (F : Finset (Fin n)) (v : Bucket n) (pos : ∀ a,0 ≤ W a)
    (pin : ∀ i ∈ F, Fixed W i (v i)) (prices : remainingRates k t r W F)
    (paid : ∀ i ∈ F,ClassAt k t r false (v i)) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 24274/1000000 * ∑ a,W a := by
  have test (e) (he : e ∈ tokens) (b) (l : 12 ≤ b) (h : b < 24) (hit : Hits b e) :
      affordable k t r W e := by
    obtain ⟨p,nn,cost,loc⟩ := prices e he
    refine ⟨p,nn,cost,?_⟩
    intro j
    by_cases mem : j ∈ F
    · intro a
      refine le_trans ?_ (mul_nonneg (nn j) (sum_nonneg fun _ _ => pos _))
      apply sum_nonpos
      intro x _
      split
      · rename_i yes
        have q := silent (paid j mem) he l h hit
        exact (pin j mem _ (by rw [update_self]; intro eq; exact q (eq ▸ yes))).le
      exact le_rfl
    exact loc j mem
  let P : Band k t r W 12 24 := localHalf pos test
  rw [←emptyHistory k t r W]
  exact rightHalf pos P ht hn

#print axioms syntheticRight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
