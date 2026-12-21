import Uniform2754ChainLateProofDpWaive
import Uniform2754ChainLateProofDpFiber

/-! Rank averaging leaves an ordered trace with a product of daily charges. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
open CensusDp

theorem day_swap (hj : j < 44) (u : Ranks (Fin n)) (t : ℕ) :
    dayExtra k (rerank k x u.2) (rerankBucket k y u) z t = dayExtra k x y z t := by
  by_cases ht : t ≤ j
  · have eq (i : Fin n) :
        rawFactor k (rerank k x u.2) (rerankBucket k y u i) j (t+1) =
          rawFactor k x (y i) j (t+1) :=
      swapFactor k x (y i) u.2 (fun c => u.1 c i) _ hj (by omega)
    simp only [dayExtra,eq]
  · have off (i : Fin n) : ¬seen z i (t+1) := by
      rw [seen]
      rintro ⟨h,_⟩
      omega
    simp [dayExtra,off]

theorem waive_swap (hj : j < 44) (u : Ranks (Fin n)) {i : Fin n} {t : ℕ}
    (h : mayWaive k x y z i t) :
    mayWaive k (rerank k x u.2) (rerankBucket k y u) z i t := by
  have eq := funext (day_swap (k:=k) (x:=x) (y:=y) (z:=z) hj u)
  refine ⟨h.1,?_,h.2.2.1,?_⟩
  · rw [flagsAt,eq]
    exact h.2.1
  · have ht := h.1
    exact (swapFactor k x (y i) u.2 (fun c => u.1 c i) (t+1) hj (by omega)).symm ▸
      h.2.2.2

theorem dated_le (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44)
    (w : (ℕ → Finset (Fin n)) → Fin n → ℕ → Prop)
    (pay : ∀ A u a, witnesses k p x y z A u a → ∀ i t, w A i t → mayWaive k x y z i t)
    (one : ∀ A i q t, w A i t → w A q t → i = q) :
    cost k p x y z ≤ ∑ A ∈ maskSet k p x y z,
      (∏ t ∈ range (j+1), ∏ i, datedFee k x y z (w A) t i) * rankPrice j A := by
  apply fiber_le hn hj (fun A => ∏ t ∈ range (j+1), ∏ i, datedFee k x y z (w A) t i)
  intro A u a h
  have eq : (∏ t ∈ range (j+1), ∏ i, datedFee k (rerank k x u.2) (rerankBucket k y u)
      z (w A) t i) = ∏ t ∈ range (j+1), ∏ i, datedFee k x y z (w A) t i := by
    apply prod_congr rfl
    intro t ht
    apply prod_congr rfl
    intro i _
    have lo := mem_range.mp ht
    unfold datedFee
    split
    · exact swapFactor k x (y i) u.2 (fun c => u.1 c i) _ hj (by omega)
    · rfl
  rw [←eq]
  exact waive_charge long h.1.choose_spec
    (fun i t g => waive_swap hj u (pay A u a h i t g)) (one A)

#print axioms dated_le
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
