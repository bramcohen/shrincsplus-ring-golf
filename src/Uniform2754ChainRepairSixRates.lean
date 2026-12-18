import Uniform2754ChainRepairSix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees
attribute [local irreducible] lines
def actual (s q z : ℕ) : Rates :=
  fun d a => localCost s d (Wide.Repair.quota s q z d a)

def transfer (p : Rates) (T : TicketTail) : List (Fin 4) → ℕ → ℕ → ℕ → ℚ
  | [],_,j,l => T j l
  | d::ds,a,j,l => ∑ t∈range 3,∑ i∈range (t+1),
       p d a t i * transfer p T ds (a+t) (j+t) (l+i)

theorem castDown (s q z : ℕ) (T : TicketTail) (ds : List (Fin 4)) (a j l : ℕ) :
    descend s q z T ds a j l=transfer (actual s q z) T ds a j l := by
  induction ds generalizing a j l with
  | nil => rfl
  | cons d ds ih =>
    rw [descend,transfer]
    simp_rw [ih]
    exact six s d (Wide.Repair.quota s q z d a)
      (fun t i => transfer (actual s q z) T ds (a+t) (j+t) (l+i))

def Valid (n s q z : ℕ) (p : Rates) :=
  ∀ d,∀ a≤n+8,∀ t≤2,∀ i≤t,actual s q z d a t i ≤ p d a t i

theorem transferBound (s q z : ℕ) (p : Rates) (T : TicketTail)
    (e : Valid n s q z p) (f : ∀ j l,0≤T j l) (ds : List (Fin 4)) (a j l : ℕ)
    (u : a+2*ds.length≤n+8) :
    0≤transfer (actual s q z) T ds a j l ∧
      transfer (actual s q z) T ds a j l≤transfer p T ds a j l := by
  induction ds generalizing a j l with
  | nil => exact ⟨f _ _,le_rfl⟩
  | cons d ds ih =>
    simp only [List.length_cons] at u
    rw [transfer,transfer]
    constructor
    · refine sum_nonneg fun t h => sum_nonneg fun i _ => ?_
      have := mem_range.mp h
      exact mul_nonneg (localNN _ _ _ _ _) (ih (a+t) (j+t) (l+i) (by omega)).1
    refine sum_le_sum fun t h => sum_le_sum fun i g => ?_
    have := mem_range.mp h
    have hi := mem_range.mp g
    have v := ih (a+t) (j+t) (l+i) (by omega)
    have w := e d a (by omega) t (by omega) i (by omega)
    exact mul_le_mul w v.2 v.1 (le_trans (localNN _ _ _ _ _) w)
#print axioms transferBound
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

