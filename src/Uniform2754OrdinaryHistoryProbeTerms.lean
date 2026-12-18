import Uniform2754OrdinaryHistoryProbeScreen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)

def avoids (a : Ticket) (T : Finset Probe) :=
  ¬probe k j r a (.early j b) ∧ ∀ q ∈ T,¬probe k j r a q

def singleAvoid (T : Finset Probe) := avg fun a => Masks.ind (avoids k j r b a T)
def signedRow (n : ℕ) (T : Finset Probe) :=
  (-1:ℚ)^T.card*(singleAvoid k j r b T)^n

theorem removeHits (U : Finset Probe) (a : Ticket) (c : Finset Probe → ℚ) :
    (if probe k j r a (.early j b) then 0 else
      ∑ T ∈ (U.filter fun q => ¬probe k j r a q).powerset,c T) =
    ∑ T ∈ U.powerset,c T * Masks.ind (avoids k j r b a T) := by
  by_cases e : probe k j r a (.early j b)
  · simp [e,Masks.ind,avoids]
  have s : (U.filter fun q => ¬probe k j r a q).powerset =
      U.powerset.filter (fun T => avoids k j r b a T) := by
    ext T
    rw [mem_filter,mem_powerset,mem_powerset,avoids]
    constructor
    · intro h
      exact ⟨fun q hq => (mem_filter.mp (h hq)).1,e,fun q hq => (mem_filter.mp (h hq)).2⟩
    rintro ⟨t,_,h⟩ q hq
    exact mem_filter.mpr ⟨t hq,h q hq⟩
  rw [if_neg e,s,sum_filter]
  simp [Masks.ind,mul_ite]

theorem signedSweep (n : ℕ) (U : Finset Probe) :
    probeSweep k j r b n U = ∑ T ∈ U.powerset,signedRow k j r b n T := by
  induction n generalizing U with
  | zero =>
    have e : (∏ _ ∈ U,(1+(-1:ℚ))) = ∑ T ∈ U.powerset,∏ _ ∈ T,(-1:ℚ) := prod_one_add U
    simp only [prod_const] at e
    simp only [probeSweep,signedRow,pow_zero,mul_one,←e]
    by_cases h : U=∅
    · simp [Masks.ind,h]
    simp [Masks.ind,h,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  | succ n ih =>
    rw [probeSweep]
    simp_rw [ih,removeHits k j r b U _ (signedRow k j r b n)]
    unfold avg
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun T _ => ?_
    rw [←mul_sum,mul_div_assoc]
    change signedRow k j r b n T * singleAvoid k j r b T = _
    rw [signedRow,signedRow,pow_succ _ n,mul_assoc]

#print axioms signedSweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
