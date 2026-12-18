import Uniform2754OutsideTripleDepleteTier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Heterogeneous per-label rates can be padded to include at least one
unit each. Each already assigned label then saves at least one unit. -/
theorem erasePrices (p : Fin n → ℚ) (lo : ∀ i,1/2048 ≤ p i)
    {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    (∑ i ∈ S,p i) + (L.length:ℚ)/2048 ≤ ∑ i,p i := by
  induction ok with
  | start => simp
  | @add S L i e prev hi _ ih =>
    rw [List.length_cons,Nat.cast_succ]
    rw [←sum_erase_add S p hi] at ih
    linarith only [ih,lo i]

theorem depletedRow (nn : ∀ a,0 ≤ W a) {q : ℚ} {e : Token}
    {S : Finset (Fin n)} {L : History n} (ok : Available S L)
    (p : Fin n → ℚ) (total : (∑ i ∈ S, p i) ≤ q)
    (localPrice : ∀ i, Local k t r W i e (p i)) :
    (∑ i ∈ S,mass W (realizes k t r ((e,i)::L))) ≤ q * mass W (realizes k t r L) := by
  refine le_trans (sum_le_sum fun i hi => localized ok hi (localPrice i)) ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right total (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

def PaddedRates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℕ) :=
  ∀ e ∈ tokens, lower e < 512 →
    ∃ p : Fin n → ℚ, (∀ i,1/2048 ≤ p i) ∧ (∑ i,p i) ≤ (Q:ℚ)/2048 ∧
      ∀ i, Local k t r W i e (p i)

def localDepletion {Q : ℕ} (nn : ∀ a, 0 ≤ W a) (rates : PaddedRates k t r W Q) :
    LeftDepletion k t r W Q where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row {S L} ok e u lo := by
    obtain ⟨p,hp,price,localPrice⟩ := rates e u lo
    refine depletedRow nn ok p ?_ localPrice
    have a := (erasePrices p hp ok).trans price
    have b : (Q:ℚ) ≤ ((Q-L.length:ℕ):ℚ)+L.length := by
      exact_mod_cast (show Q ≤ (Q-L.length)+L.length by omega)
    linarith only [a,b]

theorem heterogeneousNear {Q : ℕ} {q : ℚ} (nn : ∀ a,0 ≤ W a)
    (rates : PaddedRates k t r W Q)
    (root : ∃ p : Fin n → ℚ, (∑ i,p i) ≤ q/2048 ∧ ∀ i, Local k t r W i (0,0) (p i))
    (room : (7/4)*reserve Q + q ≤ 32)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * ∑ a,W a := by
  obtain ⟨p,price,localPrice⟩ := root
  have h := depletedNear nn (localDepletion nn rates)
    (depletedRow nn .start p price localPrice) room ht hn
  simpa only [localDepletion,show mass W (realizes k t r []) = ∑ a,W a by simp [mass,realizes]] using h

#print axioms heterogeneousNear
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
