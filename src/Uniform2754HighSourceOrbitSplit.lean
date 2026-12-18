import Uniform2754HighSourceOrbitRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (u : Joint.Query)
    (p : ℕ → ℚ) (C : Programs (firstFrame k y i) k (i+1) u)
    (A B : Demands u C n)

def combine : Demands u C n :=
  fun a d s e g j b => A a d s e g j b + B a d s e g j b

theorem invoiceAdd (s : Shape) (x : Bucket 3) (b : Bucket n) :
    invoices u C (combine k i y u C A B) x s b =
    invoices u C A x s b + invoices u C B x s b := by
  unfold invoices request combine
  simp only [add_mul,sum_add_distrib,add_div]

def prefixBill (x : Bucket 3) :=
  ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
    booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
    0 ≤ avg (A a d s e g j) ∧
      (n.descFactorial 3:ℚ)*(threeRate k i ^ 3 * avg (A a d s e g j)) ≤
        p (a+u.extra)*dated u a d*(C a d s e).w j

theorem pairBudget (early : i<8)
    (init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1))
    (x : Bucket 3) (a0 : prefixBill k i y u p C A x) (b0 : prefixBill k i y u p C B x) :
    actualFees u p C (combine k i y u C A B) x := by
  intro a d m s e he g j z
  obtain ⟨l,h⟩ := a0 a d m s e he g j z
  obtain ⟨r,w⟩ := b0 a d m s e he g j z
  let N := (n.descFactorial 3:ℚ)
  have pos : 0 ≤ N := by unfold N;positivity
  unfold combine
  rw [avgPlus,init,mul_left_comm]
  have left := mul_nonneg pos l
  have right := mul_nonneg pos r
  rw [mul_left_comm] at h w
  exact branchFees s k i y early (mul_add N _ _).le left right h w
#print axioms invoiceAdd
#print axioms pairBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
