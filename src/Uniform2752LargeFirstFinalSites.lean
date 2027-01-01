import Uniform2752LargeFirstPositionMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def finalSites (k : Fin 3) (v : Fin q → Tape45 (Event.width k)) :=
  fun l => (paths45 k v l).site 44

def assigned (k : Fin 3) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) (v : Fin q → Tape45 (Event.width k)) :=
  if ∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2 then G v else 0

theorem as_columns (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) :
    avg (fun t => guardQuote k (changeColumn k r t) A f G) =
      columnBill (finalSites (q := q) k) ((Event.path k r).site 44) (assigned k A f G) := by
  apply congrArg avg
  funext t
  unfold guardQuote
  rw [target_end]
  refine sum_congr rfl fun n _ => ?_
  refine congrArg (· / (n.val.factorial : ℚ)) (sum_congr rfl fun g _ => ?_)
  apply congrArg avg
  funext v
  apply congrArg avg
  funext a
  have test : Witness.covers
      (fun l => Contacts.Masks.supplies (columns45 k v a l) (realize ((Event.path k r).site 44) t))
      (Witness.home (columns45 k v a) (realize ((Event.path k r).site 44) t)) g =
      goodColumns (finalSites k v) ((Event.path k r).site 44) g t a := rfl
  unfold assigned
  rw [test]
  by_cases ok : goodColumns (finalSites k v) ((Event.path k r).site 44) g t a <;> simp [ok]

theorem mean_bound (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) (c z : ℕ) (K : ℚ) (hk : 0 ≤ K)
    (hg : ∀ v, 0 ≤ G v)
    (active : ∀ v, G v ≠ 0 → (atCenter (finalSites k v) ((Event.path k r).site 44)).card = c)
    (base : plainQuote k A f G ≤ K)
    (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (finalSites k) ((Event.path k r).site 44) d (assigned k A f G) ≤
        ((z : ℚ) / 2048)^n.val * K) :
    meanQuote k r A f G ≤ guardPrice guardCounts c z * K := by
  unfold meanQuote
  rw [as_columns]
  refine capped_price _ _ c z (assigned k A f G) ?_ ?_ K hk base paid
  · intro v
    unfold assigned
    split
    · exact hg _
    exact le_rfl
  intro v hv
  apply active
  intro e
  exact hv (by simp [assigned,e])

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def prior (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (v : Fin q → Tape45 (Event.width k)) :=
  frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v)

theorem final_count (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (v : Fin q → Tape45 (Event.width k)) (paid : prior P k j b t r M S v ≠ 0) :
    (atCenter (finalSites k v) ((Event.path k r).site 44)).card =
      (t.state (Fin.last 11)).1.val := by
  unfold prior frontWeight at paid
  split at paid
  · next h => exact (h.2.1 (Fin.last 10)).2.1.symm
  exact (paid rfl).elim

end Refresh
namespace UnionLaw
open PhysicalRanks Contacts
variable {I X V L : Type} [Fintype V] [Fintype L] [DecidableEq L]

theorem avg_distribute [Fintype X] (D : Finset I) (w : I → ℚ) (f : I → X → ℚ) :
    avg (fun x => ∑ i ∈ D, w i * f i x) = ∑ i ∈ D, w i * avg (f i) := by
  unfold avg
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun i _ => by rw [← mul_sum,mul_div_assoc]

theorem bill_distribute (s : V → L → Site) (x : Site) (D : Finset I)
    (w : I → ℚ) (F : I → V → ℚ) :
    columnBill s x (fun v => ∑ i ∈ D, w i * F i v) =
      ∑ i ∈ D, w i * columnBill s x (F i) := by
  unfold columnBill
  rw [← avg_distribute D w]
  apply congrArg avg
  funext t
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_rhs =>
    simp only [← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
  refine congrArg (· / (n.val.factorial : ℚ)) (sum_congr rfl fun g _ => ?_)
  rw [← avg_distribute D w]
  apply congrArg avg
  funext v
  rw [← avg_distribute D w]
  apply congrArg avg
  funext a
  by_cases h : goodColumns (s v) x g t a <;> simp [h]

end UnionLaw
#print axioms Refresh.as_columns
#print axioms Refresh.mean_bound
#print axioms Refresh.final_count
#print axioms UnionLaw.bill_distribute
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
