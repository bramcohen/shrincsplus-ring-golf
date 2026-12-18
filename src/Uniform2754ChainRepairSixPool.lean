import Uniform2754ChainRepairSixRates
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

theorem transferOn (p : Rates) (ds : List (Fin 4)) (a j l : ℕ) (T U : TicketTail)
    (e : ∀ b≤2*ds.length,∀ r≤b,T (j+b) (l+r)=U (j+b) (l+r)) :
    transfer p T ds a j l=transfer p U ds a j l := by
  induction ds generalizing a j l with
  | nil => exact e 0 (by simp) 0 le_rfl
  | cons d ds ih =>
    rw [transfer,transfer]
    refine sum_congr rfl fun t h => sum_congr rfl fun i g => congrArg (_ * ·) ?_
    apply ih
    intro b hb r hr
    rw [Nat.add_assoc,Nat.add_assoc]
    have := mem_range.mp h
    have gi := mem_range.mp g
    simp only [List.length_cons] at e
    exact e _ (by omega) _ (by omega)

theorem transferSum {I : Type} (p : Rates) (ds : List (Fin 4)) (a j l : ℕ)
    (D : Finset I) (T : I → TicketTail) (W : I → ℚ) :
    transfer p (fun u v => ∑ i∈D,W i*T i u v) ds a j l =
       ∑ i∈D,W i*transfer p (T i) ds a j l := by
  induction ds generalizing a j l with
  | nil => rfl
  | cons d ds ih =>
    simp only [transfer,ih,mul_sum]
    rw [sum_comm (s:=D)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
    ring

def indices := (range 9).sigma fun j => range (j+1)
def pointMass (x : Σ _ : ℕ,ℕ) : TicketTail := fun j l => if j=x.1 ∧ l=x.2 then 1 else 0
def tensor (p : Rates) (a : ℕ) (M : Finset (Fin 4)) (x : Σ _ : ℕ,ℕ) :=
  transfer p (pointMass x) (holesFor M) a 0 0

theorem tensorEq (p : Rates) (a : ℕ) (M : Finset (Fin 4)) (T : TicketTail) :
    transfer p T (holesFor M) a 0 0 =
      ∑ x∈indices, T x.1 x.2 * tensor p a M x := by
  unfold tensor
  rw [←transferSum _ _ _ _ _ _ pointMass (fun x => T x.1 x.2)]
  apply transferOn
  intro j h l g
  have u : (holesFor M).length≤4 := List.length_filter_le .. 
  simp only [Nat.zero_add]
  rw [sum_eq_single_of_mem ⟨j,l⟩ (by simp [indices];omega)]
  · simp [pointMass]
  rintro ⟨i,r⟩ _ ne
  simp [pointMass]
  intro e f
  exact False.elim (ne (by simp [e,f]))
#print axioms tensorEq
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

