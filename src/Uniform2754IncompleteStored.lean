import Uniform2754IncompleteRootGrid

namespace Uniform2754.IncompleteRows.Stored
open Finset BlockFold IncompleteLaw IncompleteEndFold
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

def stages (R : Roots) (rho : ℕ → ℚ≥0) (b a e : ℕ) :=
  let p := price R a e
  let word : ℕ → Bool → Bool → WordBlock := fun i guard paid =>
    ⟨28,i,guard,p,rho,tableOf spec32 p i paid⟩
  if b = 36 then chain36 (word 4 true false) (word 0 false true)
    else chain40 (word 0 true false) 28 (p 0)

/-- Exactly the deferred 36 + 24 end vectors. The proof is about the
whole kernel step, not just a comparison at zero incoming centers. -/
structure Ends (R : Roots) (rho : ℕ → ℚ≥0) where
  top : ℕ → ℕ → ℕ → Vec End ℚ≥0
  checked : ∀ b a e, (b = 36 ∧ a ≤ 8 ∨ b = 40 ∧ a ≤ 5) → e ∈ [4,6,7,8] →
    Reach kernel (stages R rho b a e)
      (guardSeed (billOf fee) (price R a e (44-b))) (top b a e)

/-- Entry comparison in the form supplied by entry28_closed and
entry32_closed. The array already includes the dyadic divisor. -/
structure Waves where
  data : ℕ → ℕ → ℕ → ℚ≥0
  checked : ∀ b, b = 28 ∨ b = 32 → ∀ w : ℕ → ℕ → ℚ≥0,
    IncompleteBlockFold.entry 29 w
      (foldVal (fun c => IncompleteBlockFold.kernel (blocks c))
        (if b = 28 then [32,28] else [32]) (IncompleteBlockFold.seed IncompleteSeedForm.virt))
    ≤ ∑ i ∈ range 30, ∑ j ∈ range 30, w i j * data b i j

variable {R : Roots} {rho : ℕ → ℚ≥0} (W : Waves) (E : Ends R rho)

def node (q b a e r : ℕ) : ℚ≥0 :=
  if b = 28 ∨ b = 32 then
    ∑ i ∈ range 30, ∑ j ∈ range 30, waveWeight R q a e r i j * W.data b i j
  else if b = 44 then terminal R rho q b a e r
  else ∑ h ∈ range 29, names q h r * E.top b a e ⟨0,h,r⟩

theorem endEntry (q b a e r : ℕ) (ok : b = 36 ∧ a ≤ 8 ∨ b = 40 ∧ a ≤ 5)
    (he : e ∈ [4,6,7,8]) (hr : r ≤ 28) :
    terminal R rho q b a e r ≤ ∑ h ∈ range 29, names q h r * E.top b a e ⟨0,h,r⟩ := by
  rw [terminal]
  simp only [if_neg (show b ≠ 44 by omega)]
  let wt := fun h s => if s = r then names q h r else 0
  refine (rowBound _ 28 wt (E.checked b a e ok he)).trans ?_
  rw [entry,EntryMixVia,Finset.sum_product]
  apply sum_le_sum
  intro h _
  rw [sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · simp [wt]
  · intro i _ ne; simp [wt,ne]

theorem nodeBound {t b : ℕ} (ok : Route.allowed t (.cut b)) (q e r : ℕ)
    (he : e ∈ [4,6,7,8]) (hr : r ≤ 28) :
    let a := t+22-b
    (if b = 28 then wave R q a e r [32,28] else if b = 32 then wave R q a e r [32]
     else terminal R rho q b a e r) ≤ node W E q b a e r := by
  obtain ⟨cuts,_,lag,late⟩ := ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cuts
  dsimp only
  unfold node
  by_cases early : b = 28 ∨ b = 32
  · rw [if_pos early]
    have h := W.checked b early (waveWeight R q (t+22-b) e r)
    by_cases h28 : b = 28
    · rw [if_pos h28] at h ⊢
      exact h
    rw [if_neg h28] at h ⊢
    rw [if_pos (early.resolve_left h28)]
    exact h
  · rw [if_neg early]
    rw [if_neg (show b ≠ 28 by omega),if_neg (show b ≠ 32 by omega)]
    split
    · exact le_rfl
    exact endEntry E q b (t+22-b) e r (by omega) he hr

#print axioms nodeBound

def storedRate (P : Windows) (q t r : ℕ) : Route → ℚ≥0
  | .path => rate P R rho q t r .path
  | .cut b =>
    let ph := projection P q b t
    ((ph.1 : ℚ≥0) / 2^ph.2) / 2^((b-(t+22))*(r-1)) *
      chord R r (fun e => node W E q b (t+22-b) e r)

theorem rateBound (P : Windows) (mono : ∀ n, Monotone (R.up n))
    {t : ℕ} {v : Route} (ok : Route.allowed t v) (q r : ℕ) (hr : r ≤ 28) :
    rate P R rho q t r v ≤ storedRate W E P q t r v := by
  cases v with
  | path => exact le_rfl
  | cut b =>
    rw [rate,storedRate]
    exact mul_le_mul_of_nonneg_left
      (chord_mono R mono r (fun e he => nodeBound W E ok q e r he hr)) (by positivity)

#print axioms rateBound
end
end Uniform2754.IncompleteRows.Stored
