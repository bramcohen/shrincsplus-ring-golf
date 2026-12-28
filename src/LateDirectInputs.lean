import LateDirectTerminal
import LateDirectInvoice
import LateDirectCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
open Finset Ending _root_.Uniform2754.LateProduct.Fast.Direct
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def date (b : ℕ) (c : Fin 4) : Fin 44 := ⟨(4*b+c.val)%44,by omega⟩
def blockOf (p : Fin 44) : Fin 11 := ⟨p.val/4, by omega⟩

theorem late_date {b : ℕ} (lo : 8 ≤ b) (hi : b ≤ 10) (c : Fin 4) :
    8 ≤ (blockOf (date b c)).val := by
  simp only [blockOf, date, Nat.mod_eq_of_lt (show 4*b+c.val < 44 by omega)]
  omega

structure Prices where
  rates : ℕ → Library 28
  fine : ℕ → Fin 44 → Window → TailTable
  pool : ℕ → Fin 44 → ℕ → TailTable

namespace Prices
variable (P : Prices)

def choice (n : ℕ) (p : Fin 44) (w : Window) : TailTable := fun o a s =>
  if a < (if n < 20 then 4 else 3) then P.fine n p w o a s
  else P.pool n p (w.x+w.y+w.z) o a s

def make (f : Fin 11 → ℕ → Library 28 → (Window → TailTable) →
    (ℕ → ℕ → TailTable) → Sheet) (n b : ℕ) (c : Fin 4) :=
  let p := date b c
  let g := f (blockOf p) n (P.rates (p.val%4))
  let pool := fun _ : ℕ => fun r => P.pool n p r
  if n ≤ 8 then g (P.fine n p) pool else g (P.choice n p) pool

/-- The two projection functions used by lastSheet, kept here so that
checking the recurrence does not import the final cap reduction. -/
def original (u : ℕ) (b : Fin 11) (n : ℕ) (A : Library 28) (J : Window → TailTable)
    (F : ℕ → ℕ → TailTable) : Sheet :=
  let P := Ending.page b n u A J F
  ⟨fun i w => P.detailed i false w, fun i k r => P.pooled i false k r⟩

def invoices (n : ℕ) := book n (P.make sheet n)

theorem compare (u n b : ℕ) (c : Fin 4) (R : Sheet → Sheet → Prop)
    (h : ∀ A J F, R (original u (blockOf (date b c)) n A J F)
      (sheet (blockOf (date b c)) n A J F)) :
    R (P.make (original u) n b c) (P.make sheet n b c) := by
  by_cases small : n ≤ 8
  · simp only [make, if_pos small]
    exact h _ _ _
  simp only [make, if_neg small]
  exact h _ _ _

theorem invoices_ok (u n : ℕ) : Invoices n (P.make (original u) n) (P.invoices n) := by
  refine book_ok n (P.make (original u) n) (P.make sheet n) ?_ ?_
  · intro b lo hi i w hw _
    refine sum_le_sum fun c _ => ?_
    apply P.compare u n b c (fun S T => S.kept i w ≤ T.kept i w)
    intro A J F
    exact le_of_eq (kept_eq (late_date lo hi c) u A J F i w hw).symm
  intro b lo hi i k r hk
  refine sum_le_sum fun c _ => ?_
  apply P.compare u n b c (fun S T => S.other i k r ≤ T.other i k r)
  intro A J F
  exact le_of_eq (other_eq (late_date lo hi c) u A J F i k r hk).symm

def test (u n N : ℕ) := check u n (P.invoices n) N

theorem verified {N : Fin 3 → Fin 28 → ℕ}
    (tests : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      P.test (Event.width k) (i.val+1) (N k i) = true) :
    SharedCaps N deck P.invoices ∧ ∀ u n, Invoices n (P.make (original u) n) (P.invoices n) :=
  ⟨check_caps tests, P.invoices_ok⟩

end Prices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
