import Uniform2754HighSourceOrbitDemand
import Uniform2754HighSourceOrbitSelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {f : FrameOf} {k : Fin 3} {t n : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
    (C : Programs f k t u)

abbrev Demands (n : ℕ) := ∀ a d s e, Claim (C a d s e) n

def invoices (D : Demands u C n) (x : Bucket 3) (s : Shape) (b : Bucket n) :=
  ∑ a ∈ range (u.total+1), ∑ d ∈ range (u.total-a+1), ∑ e ∈ Joint.terms.toFinset,
    request (C a d s e) (D a d s e) x b

def reserve (x : Bucket 3) (s : Shape) :=
  ∑ a ∈ range (u.total+1), p (a+u.extra) * ∑ d ∈ range (u.total-a+1),
    dated u a d * ∑ e ∈ Joint.terms.toFinset,payout (C a d s e) x

def charged (D : Demands u C n) :=
  ∀ a d,a+d ≤ u.total → ∀ s e,e ∈ Joint.terms →
    available (C a d s e) (D a d s e) (p (a+u.extra)*dated u a d)

theorem invoiceBound (D : Demands u C n) (h : charged u p C D) (x : Bucket 3) (s : Shape) :
    avg (invoices u C D x s) ≤ reserve u p C x s := by
  unfold invoices reserve
  rw [avgFinite]
  apply sum_le_sum
  intro a ha
  rw [avgFinite,mul_sum]
  apply sum_le_sum
  intro d hd
  rw [avgFinite,←mul_assoc,mul_sum]
  apply sum_le_sum
  intro e he
  rw [mem_range] at ha hd
  exact requestAvg _ _ x _ (h a d (by omega) s e (List.mem_toFinset.mp he))

theorem reserves (x : Bucket 3) (age : u.floorAge=0) :
    collect 0 (reserve u p C x)=disburse u p C x := by
  unfold collect reserve disburse fee
  simp only [collect,age,if_true,mul_add,sum_add_distrib]

theorem receipt (D : Demands u C n) (h : charged u p C D) (x : Bucket 3)
    (age : u.floorAge=0) (w : Shape → Bucket n → ℚ)
    (covered : ∀ s b,w s b ≤ invoices u C D x s b) :
    collect 0 (fun s => avg (w s)) ≤ disburse u p C x := by
  have z (s) : avg (w s) ≤ reserve u p C x s :=
    (avgMono (covered s)).trans (invoiceBound u p C D h x s)
  rw [←reserves u p C x age]
  exact add_le_add (z .full) (add_le_add (z .left) (z .right))
#print axioms receipt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
