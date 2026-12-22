import Uniform2754OrderedGapEndCharge
import Uniform2754OrderedGapLanes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Forest.Physical
open Paired.Forest Single Single.Forward

variable {n j l m : ℕ} {k : Fin 3} {hj : j < 26} {A : Weights m}

theorem Offers.tariff (h : Offers A n k hj l) :
    Single.Tariff (pooled57Price A n k j) := by
  have coef (d : ℕ) (hd : d ∈ range (n+1)) : 0 ≤ ∑ i ∈ kept57 n j, A.coef i d :=
    sum_nonneg fun i hi => h.nn i hi d (Nat.lt_succ_iff.mp (mem_range.mp hd))
  have tail (t : Fin m) : 0 ≤ ∑ i ∈ kept57 n j, A.tail i t :=
    sum_nonneg fun i hi => h.nt i hi t
  constructor
  · intro s
    exact add_nonneg (sum_nonneg fun d hd => mul_nonneg (forecastNN (k:=k) (n:=n) (j:=j) s d) (coef d hd))
      (sum_nonneg fun t _ => mul_nonneg ((h.fee t).nn s) (tail t))
  intro s r e
  exact add_le_add (sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
      (e.forecast_le n k j d) (coef d hd))
    (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ((h.fee t).mono s r e) (tail t))

theorem ledger_price {P : Policy} (J : ℕ → Ledger)
    (start : CoveredBy n (root n (Event.width k)) ((J 0).bill n))
    (next : ∀ a < 6, (J a).Next (J (a+1)) n (Event.width k) a P)
    (hn : n ≤ 73) (b : Fin 11) (c : ℕ) (hc : c < 4) (date : 4*b.val+c < 26)
    (ready : (J b.val).Ready n (Event.width k) b.val P)
    (offer : Offers A n k date (b.val+1)) {q : ℚ}
    (price : commonPrice k n * (Load.unitCap k *
      (J b.val).terminal n (Event.width k) b.val c (pooled57Price A n k (4*b.val+c))) ≤ q) :
    word57 k n (4*b.val+c) q := by
  have hu : Width (Event.width k) := by unfold Width; fin_cases k <;> decide +kernel
  apply (Ledger.scan J hu hn start next).priced hn b c hc date A offer
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Ledger.end_bound J hu hn hc offer.tariff start ready) (Load.capPos k))
    (by unfold commonPrice Load.common; positivity)) price

#print axioms ledger_price
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
