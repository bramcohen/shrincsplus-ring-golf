import Uniform2754HighSourcePoint
import Uniform2754HighSourcePersist
import Uniform2754HighSourceBill
import Uniform2754HighSourceCut
import Alias29ContactsPairAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
section
section
open Finset Contacts Batch
open scoped Classical
abbrev Active (k : Fin 3) (q : ℕ) := 28 < q ∧ q < edgeCut k
def AtEndpoint (k : Fin 3) (e : ℕ) :=
  ∃ i < 98, Active k (i+1) ∧ dest k (i+1) = e

theorem tierCheck : ∀ (k : Fin 3) (i : Fin 98), Active k (i.val+1) →
    i.val+1 ≤ (allocation k.val (i.val+1)).endpoint ∧
    (allocation k.val (i.val+1)).endpoint ≤ 77 ∧
    (allocation k.val (i.val+1)).endpoint = dest k (i.val+1)+1 := by
  unfold Active
  decide +kernel

theorem endpointRange {k : Fin 3} {e : ℕ} (h : AtEndpoint k e) :
    29 ≤ e+1 ∧ e+1 ≤ 77 := by
  obtain ⟨i,hi,hq,rfl⟩ := h
  have g := tierCheck k ⟨i,hi⟩ hq
  dsimp only at g
  unfold Active at hq
  omega

theorem sourceKept {k : Fin 3} {i : ℕ} (hi : i < 98) (hq : Active k (i+1))
    {c : Cell} (v : Cell.valid (i+1+1) c) :
    Cell.kept (dest k (i+1)+1+1) c := by
  have h := tierCheck k ⟨i,hi⟩ hq
  dsimp only at h
  exact keptOfValid (by omega) (by omega) v

theorem reducedBaseline (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (late : ∀ k e, AtEndpoint k e → LateBound k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, if Active k (i+1) then extra k i else 0) ≤ correction) :
    largeBill (during deepRate) ≤ 1531/10^6 := by
  refine baseline (fun k i => if Active k (i+1) then extra k i else 0) ?_ ?_ corr
  · intro k i hi
    by_cases h : Active k (i+1)
    · rw [if_pos h]
      exact early k i hi h
    refine ⟨0,0,0,?_,by positivity,by positivity,by positivity⟩
    simp only [weighted,if_neg h,add_zero,le_refl]
  intro k e _
  by_cases h : AtEndpoint k e
  · exact late k e h
  have zero : grouped k e = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases t : dest k (i+1) = e
    · have v : ¬Active k (i+1) := fun a => h ⟨i,mem_range.mp hi,a,t⟩
      simp only [if_pos t,weighted,if_neg v]
    exact if_neg t
  unfold LateBound
  rw [zero]
  positivity
#print axioms sourceKept
#print axioms reducedBaseline
end

open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) {n : ℕ}

theorem ticketStep (a : Bucket n) (x : Ticket) (i : ℕ) (lo : 26 ≤ i) :
    (2045:ℚ)/2048 * Masks.ind (deepAt i k n a x) ≤
      avg (fun y => Masks.ind (deepAt i k (n+1) (more n a y) x)) := by
  by_cases h : deepAt i k n a x
  · have hi := h.2.1
    obtain ⟨z,good⟩ := persists k a x h
    let s := (Event.path k x).site i
    let t := source s (!((Event.path k x).dir i))
    have one : 1 ≤ avg (fun y => Masks.ind (deepAt i k (n+1) (more n a y) x) +
        Masks.ind ((Event.path k y).site i = s) +
        Masks.ind ((Event.path k y).site i = t) +
        Masks.ind ((Event.path k y).site (i+1) = z)) := by
      rw [← avgConst (A:=Ticket) 1]
      apply avgMono
      intro y
      have g : (Event.path k y).site i ≠ s → (Event.path k y).site i ≠ t →
          (Event.path k y).site (i+1) ≠ z → deepAt i k (n+1) (more n a y) x := good y
      unfold Masks.ind
      split_ifs <;> first | norm_num | contradiction
      all_goals exfalso; tauto
    rw [avgPlus,avgPlus,avgPlus] at one
    rw [show Masks.ind (deepAt i k n a x) = 1 from if_pos h]
    linarith only [one,pointAt k i (by omega) (by omega) s,pointAt k i (by omega) (by omega) t,
      pointAt k (i+1) (by omega) (by omega) z]
  rw [show Masks.ind (deepAt i k n a x) = 0 from if_neg h,mul_zero,←avgConst (A:=Ticket) 0]
  exact avgMono (fun y => by unfold Masks.ind; split <;> norm_num)

theorem occurrenceStep (n i : ℕ) (lo : 26 ≤ i) :
    occurrenceCost (deepAt i) k n ≤ 2048/2045 * occurrenceCost (deepAt i) k (n+1) := by
  suffices h : (2045:ℚ)/2048 * occurrenceCost (deepAt i) k n ≤
      occurrenceCost (deepAt i) k (n+1) by linarith only [h]
  unfold occurrenceCost
  rw [avgCongr (insertOne n),avgProd,←avgTimes]
  apply avgMono
  intro a
  change _ ≤ avg (fun y => Load.unitCap k * avg (fun x =>
    Masks.ind (deepAt i k (n+1) (more n a y) x)))
  rw [avgTimes,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [←avgTimes,swapAvg (fun y x => Masks.ind (deepAt i k (n+1) (more n a y) x))]
  exact avgMono (fun x => ticketStep k a x i lo)

theorem lateStep (n : ℕ) : after k n ≤ 2048/2045 * after k (n+1) := by
  rw [after,after,mul_sum]
  apply sum_le_sum
  intro i _
  split
  · simp
  exact occurrenceStep k n i.val (by omega)

theorem lateLift {e : ℕ} (h : n ≤ e) :
    after k n ≤ (2048/2045:ℚ)^(e-n) * after k e := by
  induction e,h using Nat.le_induction with
  | base => simp
  | succ e h ih =>
    refine ih.trans ?_
    rw [show e+1-n = e-n+1 by omega,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lateStep k e) (by positivity)
#print axioms ticketStep
#print axioms lateLift
end

open Contacts Finset Batch
open scoped Classical
/-- Endpoint index e is zero-based. Its actual load is e+1. -/
def endpointWeight (k : Fin 3) (e : ℕ) :=
  ∑ i ∈ range 98, if dest k (i+1) = e ∧ Active k (i+1) then
      (10:ℚ)^6 * npos k * Load.common k.val (i+1) * (2048/2045:ℚ)^(e-i) else 0

theorem groupLift (k : Fin 3) (e : ℕ) :
    grouped k e ≤ endpointWeight k e * after k (e+1) := by
  rw [grouped,endpointWeight,sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases t : dest k (i+1) = e
  · by_cases a : Active k (i+1)
    · rw [if_pos t,weighted,if_pos a,if_pos (And.intro t a),mul_assoc _ _ (after k (e+1))]
      apply mul_le_mul_of_nonneg_left _ (by unfold Load.common; positivity)
      have h := tierCheck k ⟨i,mem_range.mp hi⟩ a
      dsimp only at h
      have g := lateLift k (n:=i+1) (e:=e+1) (by omega)
      simpa only [Nat.add_sub_add_right] using g
    rw [if_pos t,weighted,if_neg a,if_neg (fun x => a x.2),zero_mul]
  rw [if_neg t,if_neg (fun x => t x.1),zero_mul]

def EndpointQuote (k : Fin 3) (e : ℕ) :=
  endpointWeight k e * after k (e+1) ≤ (allocation k.val (e+1)).late / (2:ℚ)^20

theorem highBaseline (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, if Active k (i+1) then extra k i else 0) ≤ correction) :
    largeBill (during deepRate) ≤ 1531/10^6 :=
  reducedBaseline extra early (fun k e h => (groupLift k e).trans (late k e h)) corr
#print axioms groupLift
#print axioms highBaseline
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
