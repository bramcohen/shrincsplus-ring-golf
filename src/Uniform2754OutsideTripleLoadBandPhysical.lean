import Uniform2754OutsideTripleLoadBandPremium
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem Ages.pricePos (a : Ages n) (i : Fin n) : 0 ≤ a.price i := by
  have hb := a.pos
  have h := a.nonnegative i
  unfold price units
  split_ifs <;> positivity

theorem Ages.nearOffer (a : Ages n) {Q : ℕ} (cap : a.fits Q)
    {i : Fin n} (nn : ∀ x,0 ≤ W x) (paid : ∀ x,W x ≠ 0 → ClassAt k t r true (x i))
    {e : Token} {b : ℕ} (u : e ∈ tokens) (low : b < 12) (hit : Hits b e)
    (rates : ∀ j, j ≠ i → Local k t r W j e (a.price j)) :
    affordableQ Q k t r W e := by
  apply a.affords cap
  intro j
  by_cases eq : j=i
  · subst j
    intro x
    exact (paidNearZero paid u low hit x).trans (mul_le_mul_of_nonneg_right (a.pricePos i)
      (sum_nonneg fun _ _ => nn _))
  exact rates j eq

theorem Ages.survive (a : Ages n) {i : Fin n} (hi : i ∉ a.eligible) :
    a.eligible.card + 1 ≤ n := by
  have x := card_le_univ (insert i a.eligible)
  rwa [card_insert_of_notMem hi,Fintype.card_fin] at x

/-- Each marker can have its own eligibility, release sets and extra prices.
No additional estimate is needed for the prescribed offer. -/
theorem pricedAges {i : Fin n} {Q : ℕ} {c : ℚ} (cost : NearCost Q c)
    (nn : ∀ x,0 ≤ W x) (paid : ∀ x,W x ≠ 0 → ClassAt k t r true (x i))
    (ht : t < 44) (hn : n ≤ 28)
    (rate : ∀ e ∈ tokens, ∀ b, b < 12 → Hits b e →
      ∃ a : Ages n, a.fits Q ∧ ∀ j, j ≠ i → Local k t r W j e (a.price j)) :
    mass W (fun x => repair t k n x r) ≤ c * ∑ x,W x := by
  have pr : ∀ e ∈ tokens, ∀ b, 0 ≤ b → b < 12 → Hits b e → affordableQ Q k t r W e := by
    intro e u b _ low hit
    obtain ⟨a,fit,rates⟩ := rate e u b low hit
    exact a.nearOffer fit nn paid u low hit rates
  have x := loadNear cost nn (localHalfQ nn pr) ht hn
  change _ ≤ c * mass W (realizes k t r []) at x
  simpa [mass,realizes] using x

theorem narrowAges {i : Fin n}
    (nn : ∀ x,0 ≤ W x) (paid : ∀ x,W x ≠ 0 → ClassAt k t r true (x i))
    (ht : t < 44) (hn : n ≤ 20)
    (rate : ∀ e ∈ tokens, ∀ b, b < 12 → Hits b e →
      ∃ a : Ages n, i ∉ a.eligible ∧ a.bias ≤ 16/15 ∧ a.surcharge ≤ 4 ∧
      ∀ j, j ≠ i → Local k t r W j e (a.price j)) :
    mass W (fun x => repair t k n x r) ≤ 1/64 * ∑ x,W x := by
  apply pricedAges cost25 nn paid ht (by omega)
  intro e u b h g
  obtain ⟨a,l,w,d,s⟩ := rate e u b h g
  have := a.survive l
  exact ⟨a,a.cap25 (by omega) w d,s⟩

#print axioms narrowAges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
