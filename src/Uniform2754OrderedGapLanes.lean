import Uniform2754OrderedGapPass
import Uniform2754ChainRepairGapPoolVector
import Uniform2754ChainRepairGapPoolWeights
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


namespace Forest.Physical
open Paired.Forest
open Single


variable {j m : ℕ}

/-- Smallest multiplier that covers every degree for a fixed positive tilt. -/
def peak (n : ℕ) (k : Fin 3) (j : ℕ) (o : ℚ) (s : Tier) :=
  (range (n+1)).sup' (nonempty_range_iff.mpr (by omega)) fun d => forecast n k j s d / o^d

theorem peak_valid {o : ℚ} (ho : 0 < o) (s : Tier) (d : ℕ) (hd : d ≤ n) :
    forecast n k j s d ≤ peak n k j o s * o^d := by
  apply (div_le_iff₀ (pow_pos ho d)).mp
  exact le_sup' (fun a => forecast n k j s a / o^a) (mem_range.mpr (by omega))

theorem peak_mono {o : ℚ} (ho : 0 < o) : Single.Tariff (peak n k j o) := by
  constructor
  · intro s
    have h := peak_valid (n:=n) (k:=k) (j:=j) ho s 0 (Nat.zero_le n)
    rw [pow_zero,mul_one] at h
    exact (forecastNN ..).trans h
  intro s t e
  unfold peak
  refine sup'_le _ _ fun d hd => ?_
  exact (div_le_div_of_nonneg_right (e.forecast_le n k j d) (by positivity)).trans
    (le_sup' (fun a => forecast n k j t a / o^a) hd)

def lanes (n : ℕ) (k : Fin 3) (j : ℕ) (o : Fin m → ℚ)
    (C : Fin 63 → ℕ → ℚ) (T : Fin 63 → Fin m → ℚ) : Weights m :=
  ⟨o,fun t => peak n k j (o t),C,T⟩

def pooled57Price (P : Weights m) (n : ℕ) (k : Fin 3) (j : ℕ) (s : Tier) :=
  (∑ d ∈ range (n+1),forecast n k j s d * ∑ i ∈ kept57 n j,P.coef i d) +
    ∑ t,P.fee t s * ∑ i ∈ kept57 n j,P.tail i t

theorem gather57 (P : Weights m) (n : ℕ) (k : Fin 3) (j : ℕ) :
    (fun s => ∑ i ∈ kept57 n j,P.lane n k j i s) = pooled57Price P n k j := by
  funext s
  unfold Weights.lane pooled57Price
  rw [sum_add_distrib]
  congr 1 <;> simp_rw [mul_sum] <;> rw [sum_comm]

structure Offers (P : Weights m) (n : ℕ) (k : Fin 3) (hj : j<26) (l : ℕ) : Prop where
  fee : ∀ t, Single.Tariff (P.fee t)
  valid : ∀ t s,Tier.ok n s → ∀ d ≤ n,forecast n k j s d ≤ P.fee t s * (P.tilt t)^d
  nn : ∀ i ∈ kept57 n j,∀ d ≤ n,0≤P.coef i d
  nt : ∀ i ∈ kept57 n j,∀ t,0≤P.tail i t
  ticket : ∀ i ∈ kept57 n j,∃ (w : WindowPlan j i) (hw : w.depth ≤ 11),
    VectorTicket n k hj w hw l (P.coef i) ∨
      ∃ t,RoutedTicket n k hj w hw (fun d => (P.tilt t)^d) (P.tail i t)

theorem Scan.priced {P : Policy} {X : ℕ → Forward.Bill}
    (scan : Scan n (Event.width k) P X) (hi : n ≤ 73)
    (b : Fin 11) (c : ℕ) (hc : c < 4) (hj : 4*b.val+c < 26)
    (A : Weights m) {q : ℚ} (h : Offers A n k hj (b.val+1))
    (bill : commonPrice k n * (Load.unitCap k *
        endCharge n (Event.width k) b c P X (pooled57Price A n k (4*b.val+c))) ≤ q) :
    word57 k n (4*b.val+c) q := by
  have coef (i) (hi : i ∈ kept57 n (4*b.val+c)) (d) (hd : d ∈ range (n+1)) :=
    h.nn i hi d (Nat.lt_succ_iff.mp (mem_range.mp hd))
  have vec (i) (hi : i ∈ kept57 n (4*b.val+c)) (s : Tier) :=
    sum_nonneg (s:=range (n+1)) fun d hd =>
      mul_nonneg (forecastNN (k:=k) (n:=n) (j:=4*b.val+c) s d) (coef i hi d hd)
  have rest (i) (hi : i ∈ kept57 n (4*b.val+c)) (s : Tier) (t : Fin m) (_ : t ∈ univ) :=
    mul_nonneg ((h.fee t).nn s) (h.nt i hi t)
  refine scan.word hi b c hc hj (A.lane n k (4*b.val+c)) ?_ ?_ ?_
  · intro i hm
    refine ⟨fun s => add_nonneg (vec i hm s) (sum_nonneg (rest i hm s)),?_⟩
    intro s t e
    exact add_le_add (sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_right (e.forecast_le ..) (coef i hm d hd))
      (sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ((h.fee r).mono s t e) (h.nt i hm r))
  · intro i hm
    obtain ⟨w,hw,ok⟩ := h.ticket i hm
    refine ⟨w,hw,?_⟩
    intro s hs
    rcases ok with a|⟨t,a⟩
    · exact a.apply (forecastNN s) (forecastEnd s) (le_add_of_nonneg_right (sum_nonneg (rest i hm s)))
    exact a.scale ((h.fee t).nn s) (h.valid t s hs)
      ((single_le_sum (rest i hm s) (mem_univ t)).trans (le_add_of_nonneg_left (vec i hm s)))
  rw [gather57]
  exact bill

#print axioms peak_mono
#print axioms Scan.priced
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
