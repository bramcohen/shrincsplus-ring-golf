import Uniform2754OrdinaryHistoryProbePick
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)

def reciprocalHits (d : ℕ) : ℚ := 1 / (d+1:ℚ)

theorem shares {n : ℕ} (a : Bucket n) (hq : q ∈ T) :
    (∑ i,vote k j r G T q reciprocalHits a i) = probeInvoice k j r G T a := by
  unfold vote
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change (countHits k j r q a:ℚ) * (probeInvoice k j r G T a * _) = _
  by_cases h : funded k j r T a
  · obtain ⟨i,e⟩ := h q hq
    have pos : 0 < countHits k j r q a :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,e⟩⟩
    unfold reciprocalHits
    rw [←Nat.cast_add_one,Nat.sub_add_cancel pos,mul_left_comm,
      mul_one_div_cancel (by positivity : (countHits k j r q a:ℚ) ≠ 0),mul_one]
  simp [probeInvoice,Masks.ind,h]

theorem pivotExact (n : ℕ) (hq : q ∈ T) :
    weightedSweep k j r G (n+1) T =
    (n+1:ℚ)*avg (fun a : Ticket => if probe k j r a q then
      G a * adjusted k j r G (T.filter fun p => ¬probe k j r a p) q n reciprocalHits else 0) := by
  rw [←pickPivot,allSweeps]
  apply congrArg avg
  funext a
  exact (shares _ _ _ _ _ _ a hq).symm

def reduced (z : ℚ) (a : Ticket) :=
  G a * if probe k j r a q then z else 1

theorem powerAdjusted (n : ℕ) (z : ℚ) :
    adjusted k j r G T q n (fun m => z^m) = weightedSweep k j r (reduced k j r G q z) n T := by
  rw [allSweeps,adjusted]
  apply congrArg avg
  funext a
  unfold probeInvoice reduced countHits hits
  rw [prod_mul_distrib,←prod_filter,prod_const,mul_right_comm]

#print axioms pivotExact
#print axioms powerAdjusted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
