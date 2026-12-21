import Uniform2754OrderedOfferTag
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

theorem chainNonneg (g : ℕ) (bs : List ℕ) (L : List (Leg n)) : 0 ≤ chainCost g bs L := by
  induction bs generalizing L with
  | nil => cases L <;> simp [chainCost]
  | cons d ds ih =>
    cases L with
    | nil => simp [chainCost]
    | cons u us => exact mul_nonneg (Leg.costNN ..) (ih us)

/-- The terminal split may depend on the actual sequence of runs. Its total
    for each tagged route is capped before the rolling bound is applied. -/
theorem splitSweep {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j)
    (G : ℕ) (price : ℕ → Tagged n → ℚ) (part : ℕ → Tagged n → ℚ)
    (bound : ∀ d ∈ range (G+1), ∀ j ∈ V,
      price d j / 2^min G (d+1) ≤ firstCost ρ (taggedStart g bs j) *
        (chainCost g bs (taggedRoute g bs j) * part d j))
    (total : ∀ j ∈ V, (∑ d ∈ range (G+1), part d j) ≤ j.1.cost E) :
    (∑ d ∈ range (G+1), (∑ j∈V,price d j) / 2^min G (d+1)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine le_trans ?_ (evaluateOffers dates ρ good low atEnd localFees A start V valid)
  simp_rw [sum_div]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  refine (sum_le_sum fun d hd => bound d hd j hj).trans ?_
  rw [←mul_sum,←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (total j hj) (chainNonneg ..))
    (prod_nonneg fun i _ => good i _)

#print axioms splitSweep
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
