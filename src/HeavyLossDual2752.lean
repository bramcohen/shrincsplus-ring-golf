import HeavyRetainedLayer2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


structure Budget (r : Row) (cut : ℕ) where
  growth : ℕ → ℚ
  B : ℕ → ℚ
  Z : ℕ → ℚ
  zero : Z 0 = 0
  finish : B (r.last+1) = 2
  nn : ∀ t ≤ r.last+1, 0 ≤ B t
  back : ∀ t ≤ r.last, B t = B (t+1) * growth t
  pay : ∀ t ≤ r.last, growth t * (Z t + dropMass r cut t) ≤ Z (t+1)

variable {r : Row} {cut : ℕ}

def Funded (b : Budget r cut) (A : Finset (Cell n)) :=
  ∀ t ≤ r.last, ∀ v ∈ dropped r cut t, onSet r A t v.1 ≤ b.B t * pendingWeight v.1

theorem dual (b : Budget r cut) (A : Finset (Cell n)) (h : Funded b A) :
    value (onSet r A 0) (initial r) ≤
      (∑ z ∈ A, retainedCell r (reduced r cut (r.last+1)) z) + 2 * b.Z (r.last+1) := by
  have go (t : ℕ) (ht : t ≤ r.last+1) :
      value (onSet r A 0) (initial r) ≤
        value (onSet r A t) (reduced r cut t) + b.B t * b.Z t := by
    induction t with
    | zero => simp [reduced,b.zero]
    | succ t ih =>
      have le : t ≤ r.last := by omega
      refine (ih le.step).trans ?_
      refine (add_le_add (dual_step r A cut t le _ (h t le)) le_rfl).trans ?_
      rw [add_assoc,← mul_add,add_comm (dropMass r cut t),b.back t le,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b.pay t le) (b.nn _ ht))
  simpa only [set_end,b.finish] using go (r.last+1) le_rfl

def paidCell (r : Row) (cut : ℕ) (z : Cell n) :=
  retainedCell r (reduced r cut (r.last+1)) z

theorem dual_loss (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j)
    (b : Budget (rowFor k n j) cut) (h : ∀ A : Finset (Cell n), Funded b A) :
    let Y := paidCell (n:=n) (rowFor k n j) cut
    (∑ z : Cell n, (max (Y z) (2^256 * mass k hn hj z.val) - Y z)) ≤ 2*b.Z (j+1) := by
  exact envelope_loss (fun z : Cell n => mass k hn hj z.val) (paidCell (rowFor k n j) cut) (b.Z (j+1))
    (fun A => (set_initial k hn hj lo A).trans (dual b A (h A)))

#print axioms dual
#print axioms dual_loss
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
