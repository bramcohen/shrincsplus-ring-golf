import Uniform2754OrdinaryHistoryProbePivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)

theorem addCount {n : ℕ} (x : Bucket n) (a : Ticket) (h : probe k j r a q) :
    countHits k j r q (prepend a x) = countHits k j r q x + 1 := by
  unfold countHits hits
  rw [card_eq_sum_ones,card_eq_sum_ones,sum_filter,sum_filter,Fin.sum_univ_succ]
  simp [prepend,h,add_comm]

def vote {n : ℕ} (v : ℕ → ℚ) (a : Bucket n) (i : Fin n) :=
  if probe k j r (a i) q then probeInvoice k j r G T a * v (countHits k j r q a - 1) else 0

theorem voteZero {n : ℕ} (v : ℕ → ℚ) (i : Fin (n+1)) :
    avg (fun a : Bucket (n+1) => vote k j r G T q v a i) =
    avg (fun a : Bucket (n+1) => vote k j r G T q v a 0) := by
  let e := Equiv.swap i (0 : Fin (n+1))
  rw [avgCongr (Equiv.arrowCongr e (Equiv.refl Ticket))]
  apply congrArg avg
  funext a
  change vote k j r G T q v (a ∘ e) i = _
  rw [vote,vote,countSame,sameInvoice,Function.comp_apply,show e i=0 from Equiv.swap_apply_left _ _]

def adjusted (n : ℕ) (v : ℕ → ℚ) :=
  avg (fun a : Bucket n => probeInvoice k j r G T a * v (countHits k j r q a))

theorem pickPivot (n : ℕ) (v : ℕ → ℚ) :
    avg (fun a : Bucket (n+1) => ∑ i,vote k j r G T q v a i) =
    (n+1:ℚ)*avg (fun a : Ticket => if probe k j r a q then
      G a * adjusted k j r G (T.filter fun p => ¬probe k j r a p) q n v else 0) := by
  rw [avgSeries]
  rw [sum_congr rfl (fun i _ => voteZero k j r G T q v i)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply congrArg (fun t => (n+1:ℚ)*t)
  rw [avgPrepend]
  apply congrArg avg
  funext a
  by_cases h : probe k j r a q
  · rw [if_pos h,adjusted,←avgTimes]
    apply congrArg avg
    funext x
    rw [vote,if_pos (show probe k j r (prepend a x 0) q by simpa [prepend] using h),
      addCount _ _ _ _ x a h,Nat.add_sub_cancel,probeInvoice,probeInvoice,fundStep,
      Fin.prod_univ_succ]
    simp only [prepend,Fin.cons_zero,Fin.cons_succ,mul_assoc]
  simp [h,vote,prepend,avgConst]

#print axioms pickPivot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
