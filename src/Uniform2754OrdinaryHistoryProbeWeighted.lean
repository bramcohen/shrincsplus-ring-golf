import Uniform2754OrdinaryHistoryProbeQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ)

def noHits (a : Ticket) (T : Finset Probe) := ∀ q ∈ T,¬probe k j r a q
def paidAverage (T : Finset Probe) := avg fun a => G a * Masks.ind (noHits k j r a T)
def paidTerm (n : ℕ) (T : Finset Probe) := (-1:ℚ)^T.card*(paidAverage k j r G T)^n

theorem paidStep (U : Finset Probe) (a : Ticket) (c : Finset Probe → ℚ) :
    G a * (∑ T ∈ (U.filter fun q => ¬probe k j r a q).powerset,c T) =
    ∑ T ∈ U.powerset,c T * (G a * Masks.ind (noHits k j r a T)) := by
  have s : (U.filter fun q => ¬probe k j r a q).powerset =
      U.powerset.filter (fun T => noHits k j r a T) := by
    ext T
    rw [mem_filter,mem_powerset,mem_powerset,noHits]
    constructor
    · intro h
      exact ⟨fun q hq => (mem_filter.mp (h hq)).1,fun q hq => (mem_filter.mp (h hq)).2⟩
    rintro ⟨t,h⟩ q hq
    exact mem_filter.mpr ⟨t hq,h q hq⟩
  rw [s,sum_filter,mul_sum]
  apply sum_congr rfl
  intro T _
  rw [Masks.ind]
  split <;> ring

theorem weightedSigned (n : ℕ) (U : Finset Probe) :
    weightedSweep k j r G n U = ∑ T ∈ U.powerset,paidTerm k j r G n T := by
  induction n generalizing U with
  | zero =>
    have e : (∏ _ ∈ U,(1+(-1:ℚ))) = ∑ T ∈ U.powerset,∏ _ ∈ T,(-1:ℚ) := prod_one_add U
    simp only [prod_const] at e
    simp only [weightedSweep,paidTerm,pow_zero,mul_one,←e]
    by_cases h : U=∅
    · simp [Masks.ind,h]
    simp [Masks.ind,h,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  | succ n ih =>
    rw [weightedSweep]
    simp_rw [ih,paidStep k j r G U _ (paidTerm k j r G n)]
    unfold avg
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun T _ => ?_
    rw [←mul_sum,mul_div_assoc]
    change paidTerm k j r G n T * paidAverage k j r G T = _
    rw [paidTerm,paidTerm,pow_succ _ n,mul_assoc]

#print axioms weightedSigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
