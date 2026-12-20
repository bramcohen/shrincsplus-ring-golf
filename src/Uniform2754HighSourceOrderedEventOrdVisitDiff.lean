import Uniform2754HighSourceOrderedEventOrdVisitLeaf

/-! Exact difference between the cut recursion and the price charged per closed child. The difference is signed. Its definition alone gives no smallness estimate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable (q : ℚ) (r : ℕ → ℚ) (roots : ℕ → Finset Site) (W : Finset Site → ℚ)

def correction : ℕ → ℕ → Finset Site → ℚ
  | 0,t,Y => W Y - VrecR q r roots (46-t) t Y
  | n+1,t,Y =>
    let Z := Y ∪ roots t
    let K := kids Z
    ∑ A ∈ K.powerset,
      (((q*r t)^(outPar Z A).card - (q*r t)^A.card) *
        VrecVT q r roots W n (t+1) (K \ A) +
      (q*r t)^A.card * correction n (t+1) (K \ A))

theorem price_split (n t : ℕ) (Y : Finset Site) (ht : t+n ≤ 46) :
    VrecVT q r roots W n t Y =
    VrecR q r roots (46-t) t Y + correction q r roots W n t Y := by
  induction n generalizing t Y with
  | zero =>
    rw [VrecVT,correction]
    ring
  | succ n ih =>
    rw [show 46-t=46-(t+1)+1 by omega,VrecR,VrecVT,correction]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    rw [ih (t+1) _ (by omega)]
    ring

#print axioms price_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
