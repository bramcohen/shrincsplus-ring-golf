import Uniform2754OrderedExitActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
variable {G d : ℕ}





/-- The seed restriction itself has already paid for each forced direction. -/
theorem countSweep {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j)
    (i : Fin n) (G P : ℕ) (price : ℕ → Tagged n → ℚ)
    (nn : ∀ j ∈ V, 0 ≤ j.1.cost table8)
    (cap : ∀ j ∈ V, j.1.cost table8 ≤ j.1.cost E)
    (bound : ∀ d ∈ range (G+1), ∀ j ∈ V,
      let live := follows j.2.tracks i s
      (¬ matchesRun live G P d → price d j = 0) ∧
      (matchesRun live G P d →
        price d j ≤ firstCost ρ (taggedStart g bs j) *
          (chainCost g bs (taggedRoute g bs j) *
           exitFee i G P d j))) :
    (∑ d ∈ range (G+1), ∑ j∈V,price d j) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine le_trans ?_ (exitSweep dates ρ good low atEnd localFees A start V valid i G P
    (fun d j => price d j * 2^min G (d+1)) nn cap ?_)
  · apply sum_le_sum
    intro d hd
    rw [←sum_mul,mul_div_cancel_right₀ _ (by positivity)]
  intro d hd j hj
  constructor
  · intro miss
    rw [(bound d hd j hj).1 miss,zero_mul]
  intro hit
  rw [mul_div_cancel_right₀ _ (by positivity)]
  exact (bound d hd j hj).2 hit

theorem countReceipt {ρ : Fin n → Lane → ℚ} {j : Tagged n} {P : ℕ}
    (h : B≤44) (nn : ∀ i l, 0 ≤ ρ i l)
    (i : Fin n) (hg : G ≤ 8) (hd : d ≤ G) (nn8 : 0 ≤ j.1.cost table8)
    (cross : P < G → P ≤ d → i ∈ j.1.live ∧
      ∀ x ∈ S i, trace (G-P) (d-P) (play x) (goal B t))
    (pay : ∀ k, due ρ g bs j (goal B t) S k) :
    terminalMean B S j v t ≤ unitBill ρ g bs j (exitFee i G P d j) := by
  unfold exitFee
  split
  · exact receipt h nn le_rfl nn8 pay
  next late =>
    obtain ⟨on,tr⟩ := cross (by omega) (by omega)
    rw [min_eq_right (show P ≤ G by omega)]
    exact exitReceipt h nn i (by omega) (by omega) on tr pay
#print axioms countSweep
#print axioms countReceipt
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
