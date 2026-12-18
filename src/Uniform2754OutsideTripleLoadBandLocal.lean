import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleLoadBand
import Uniform2754OutsideTripleLoadBandTable25
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Individual helper prices may vary with the probe and token. -/
def affordableQ (Q : ℕ) (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (e : Token) :=
  ∃ p : Fin n → ℚ, (∀ i,0 ≤ p i) ∧ (∑ i,p i) ≤ (Q:ℚ)/2048 ∧
    ∀ i, Local k t r W i e (p i)

theorem poolRowQ {Q : ℕ} {S : Finset (Fin n)} {L : History n} {e : Token}
    (nn : ∀ a, 0 ≤ W a) (ok : Available S L) (price : affordableQ Q k t r W e) :
    (∑ i ∈ S, mass W (realizes k t r ((e,i)::L))) ≤
      (Q:ℚ)/2048 * mass W (realizes k t r L) := by
  obtain ⟨p,pos,cost,rate⟩ := price
  refine le_trans (sum_le_sum fun i hi => localized ok hi (rate i)) ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => pos i)).trans cost)
    (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

def localHalfQ {Q : ℕ} {lo hi : ℕ} (nn : ∀ a, 0 ≤ W a)
    (rate : ∀ e ∈ tokens, ∀ b, lo ≤ b → b < hi → Hits b e → affordableQ Q k t r W e) :
    LoadBand Q k t r W lo hi where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row ok e he b l h hit := poolRowQ nn ok (rate e he b l h hit)


def cost25 : NearCost 25 (1/64) where
  fee := load25Fee
  finish := load25Done
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using load25Step b s h
  price := by decide +kernel

theorem near25 (nn : ∀ a, 0 ≤ W a) (P : LoadBand 25 k t r W 0 12)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64*P.C [] :=
  loadNear cost25 nn P ht hn

#print axioms near25
#print axioms localHalfQ
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
