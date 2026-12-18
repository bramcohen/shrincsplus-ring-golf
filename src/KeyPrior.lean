import RootFitsMasks
import RawTrial
namespace Short2755.Primary.RootGame.AllRows.KeyPrior
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000

variable {K : Type} [Fintype K] (ν : Law K) (F : K → Frozen)
def good (k : K) := Masks.Caps (F k) ∧ Masks.Closed (F k)
def gate (k : K) : ℚ := if good F k then 1 else 0
omit [Fintype K] in
theorem nonneg (k : K) : 0 ≤ gate F k := by unfold gate; split <;> norm_num
omit [Fintype K] in
theorem unit (k : K) : gate F k ≤ 1 := by unfold gate; split <;> norm_num
variable (hp : 0 < ν.ev (gate F))
def accepted := CountCert.posterior ν (gate F) (nonneg F) hp

include hp in
theorem inhabited : ∃ k, good F k := by
  by_contra! hn
  have e : gate F = fun _ => 0 := funext fun k => if_neg (hn k)
  rw [e,RootGame.const] at hp
  exact (lt_irrefl _ hp)

-- The fallback is reached only on zero-weight keys in the conditional law.
def keep (k : K) := if good F k then k else Classical.choose (inhabited ν F hp)
def frozen (k : K) := F (keep ν F hp k)
theorem approved (k : K) : good F (keep ν F hp k) := by
  unfold keep
  split
  · assumption
  · exact Classical.choose_spec (inhabited ν F hp)

def masks (k : K) := Masks.mask (frozen ν F hp k) (approved ν F hp k).1
theorem ordinary (k : K) : Ordinary (frozen ν F hp k) (masks ν F hp k) :=
  (Masks.exactMask _ _).mpr (approved ν F hp k).2

theorem unchanged (k : K) (h : (accepted ν F hp).wt k ≠ 0) : frozen ν F hp k = F k := by
  by_cases ok : good F k
  · simp only [frozen,keep,if_pos ok]
  · exact False.elim (h (by simp [accepted,CountCert.posterior,gate,ok]))

variable {I D : Type} [Fintype I] [Fintype D] [Nonempty D] {α : Law I} {π : I → K × D}
variable (h : Assemble.projects α (prior ν D) π)

include h in
theorem gateMean : α.ev (fun i => gate F (π i).1) = ν.ev (gate F) := by
  rw [h (fun s => gate F s.1),priorEv]
  simp only [umean_const]

def restricted := CountCert.posterior α (fun i => gate F (π i).1) (fun i => nonneg F _)
  (by rw [gateMean ν F h]; exact hp)

theorem projects : Assemble.projects (restricted ν F hp h) (prior (accepted ν F hp) D) π := by
  intro g
  rw [restricted,CountCert.posteriorEv,gateMean ν F h,h (fun s => gate F s.1 * g s),
    priorEv,priorEv,accepted,CountCert.posteriorEv]
  simp only [umean_mul_left]

theorem loss (g : I → ℚ) (lo : ∀ i, 0 ≤ g i) (hi : ∀ i, g i ≤ 1) :
    α.ev g ≤ (restricted ν F hp h).ev g + (1-ν.ev (gate F)) := by
  have hh : 0 < α.ev (fun i => gate F (π i).1) := by rw [gateMean ν F h]; exact hp
  have e := payFailure α _ g (fun i => nonneg F (π i).1) (fun i => unit F _) hh lo hi
  rw [gateMean ν F h] at e
  exact e

#print axioms ordinary
#print axioms projects
#print axioms loss
end
end Short2755.Primary.RootGame.AllRows.KeyPrior
