import Alias29ContactsPairInteger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1750000
set_option maxRecDepth 10800
variable {u q s : ℕ} (cut : ℕ) (B : ℕ → Bill)
def allPrices (u q s : ℕ) (cut : ℕ) (B : ℕ → Bill) : Schedule :=
  fun b i j w => scheduleAt u b q s w i j (B (b+1)) cut

structure Ledger (u q s cut : ℕ) (B : ℕ → Bill) : Prop where
  terminal : ∀ i j w, validState w q → Paired.terminal q i j w ≤ bill s (B 11) i j w
  rows : ∀ b, b<11 → ∀ i j w, validState w q →
    rowNat u b q w i j (B (b+1)) cut ≤ B b i j w * rowDen u b q

theorem ledgerCertificate (hu : Width u) (h : Ledger u q s cut B) :
    Certificate u q (fun b => bill s (B b)) (allPrices u q s cut B) := by
  constructor
  · intro b hb i j w v e l
    unfold allPrices scheduleAt
    split <;> positivity
  · intro i j g w t
    have v := terminalBound t i j
    rw [Fintype.card_fin] at v
    exact v.trans (h.terminal _ _ _ (validFits t))
  · intro b hb i j g w t p a
    have m := maxLoad t a
    have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
      rw [Fintype.card_fin,populationSize];omega
    rw [sharedEq a t r,Fintype.card_fin,allPrices,scheduleAt,if_pos m]
    have z : lanes (load p false) (load p true)=load p := by funext d;cases d <;> rfl
    rw [z]
    exact invoiceUpper _ _ _ _ _ _ _ _ _ _
  intro b hb i j w v
  have hd := (validUnit hu hb).1
  rw [allPrices,scaledRow _ _ _ _ _ _ _ _ _ hd,bill]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have y := (limits b).1
  have z : 0 < rowDen u b q := by unfold rowDen costUnit; positivity
  rw [div_le_iff₀ (by exact_mod_cast z : 0 < (rowDen u b q:ℚ))]
  exact_mod_cast h.rows b hb i j w v

def firstSum (u q : ℕ) (seen : Bool) (B : Bill) :=
  ∑ k ∈ range (q+1), q.choose k * ((u-1)^(q-k) * B false seen (origin k))

theorem ledgerBill (k : Fin 3) (seen : Bool) (h : Ledger (Event.width k) q (2^192) cut B)
    (p : firstSum (Event.width k) q seen (B 0) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := by
  apply checkedFrom k seen (ledgerCertificate cut B (widthOK k) h)
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q seen (bill (2^192) (B 0)) =
      (firstSum (Event.width k) q seen (B 0):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p
#print axioms ledgerBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
