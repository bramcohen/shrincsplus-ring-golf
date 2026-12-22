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

variable {n m : ℕ} {k : Fin 3} {A : Weights m}

def rootPeak (k : Fin 3) (n : ℕ) (o : ℚ) :=
  (range (n+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero n)) fun d => rootM k n d / o^d

theorem rootPeak_valid {o : ℚ} (ho : 0 < o) (d : ℕ) (hd : d ≤ n) :
    rootM k n d ≤ rootPeak k n o * o^d := by
  apply (div_le_iff₀ (pow_pos ho d)).mp
  exact le_sup' (fun a => rootM k n a / o^a) (mem_range.mpr (by omega))

structure RootOffers (A : Weights m) (n : ℕ) (k : Fin 3) : Prop where
  pos : ∀ t, 0 < A.tilt t
  nn : ∀ i ∈ kept57 n 0, ∀ d ≤ n, 0 ≤ A.coef i d
  nt : ∀ i ∈ kept57 n 0, ∀ t, 0 ≤ A.tail i t
  ticket : ∀ i ∈ kept57 n 0, ∃ (w : WindowPlan 0 i) (hw : w.depth ≤ 11),
    VectorTicket n k (by decide : 0 < 26) w hw 1 (A.coef i) ∨
      ∃ t, RoutedTicket n k (by decide : 0 < 26) w hw (fun d => (A.tilt t)^d) (A.tail i t)

def firstPrice (A : Weights m) (n : ℕ) (k : Fin 3) :=
  (∑ d ∈ range (n+1), rootM k n d * ∑ i ∈ kept57 n 0, A.coef i d) +
    ∑ t, rootPeak k n (A.tilt t) * ∑ i ∈ kept57 n 0, A.tail i t

theorem RootOffers.priced (h : RootOffers A n k) {q : ℚ}
    (paid : commonPrice k n * (Load.unitCap k * firstPrice A n k) ≤ q) :
    individual57 k n 0 q := by
  have fee (t : Fin m) : 0 ≤ rootPeak k n (A.tilt t) := by
    have e := rootPeak_valid (k:=k) (n:=n) (h.pos t) 0 (Nat.zero_le n)
    rw [pow_zero,mul_one] at e
    exact (rootMnn k n _).trans e
  refine ⟨fun i => (∑ d ∈ range (n+1), rootM k n d * A.coef i d) +
    ∑ t, rootPeak k n (A.tilt t) * A.tail i t,?_,?_⟩
  · intro i hi
    obtain ⟨w,hw,ticket⟩ := h.ticket i hi
    refine .inl ⟨rfl,w,hw,?_⟩
    have rest (t : Fin m) (_ : t ∈ univ) := mul_nonneg (fee t) (h.nt i hi t)
    rcases ticket with v|⟨t,r⟩
    · exact v.apply (rootMnn k n) (fun _ gt => startEnd k gt)
        (le_add_of_nonneg_right (sum_nonneg rest))
    exact r.scale (fee t) (rootPeak_valid (h.pos t))
      ((single_le_sum rest (mem_univ t)).trans (le_add_of_nonneg_left
        (sum_nonneg fun d hd => mul_nonneg (rootMnn k n d)
          (h.nn i hi d (Nat.lt_succ_iff.mp (mem_range.mp hd))))))
  refine le_trans (le_of_eq ?_) paid
  congr 2
  unfold firstPrice
  rw [sum_add_distrib]
  congr 1 <;> simp_rw [mul_sum] <;> rw [sum_comm]

#print axioms RootOffers.priced
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
