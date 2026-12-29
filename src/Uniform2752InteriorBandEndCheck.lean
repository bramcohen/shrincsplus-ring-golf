import Uniform2752InteriorBandTie

/-! Apply the input shape and the actual terminal and entry
weights. The mixing comparison looks up a stored row even when
the physical count exceeds the compression threshold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Boundary
variable {u q : ℕ} {p : Inputs} {guard : ℕ → ℕ → ℚ}

theorem Ends.mix (h : Ends u q p guard) {H : ℕ → ℕ → ℕ → ℚ}
    (fit : MixFit p.front p.blocks H)
    {b c : ℕ} {B : BlockIn} {fi : FlagIn}
    (hb : B ∈ p.blocks[b]?) (first : B.first = true) (hf : fi ∈ B.flags) (hc : c ≤ 28)
    (V : QFlags) (Z : QChanges) (m : Bool) (actual : ℕ → ℚ) (cost : Change → ℚ)
    (a0 : ∀ d ∈ changes V Z fi, 0 ≤ actual d.1)
    (cost0 : ∀ d ∈ changes V Z fi, 0 ≤ cost d)
    (cap : ∀ d, actual d ≤ H fi.f (index (10-b) c) d)
    (bound : ∀ d ∈ changes V Z fi,
      cost d ≤ component m (qat d.2 (index (10-b) c)) / p.den) :
    ((changes V Z fi).map fun d => cost d * actual d.1).sum ≤
      component m (qat (qflagStep p.den p.front V Z true fi).1 (index (10-b) c)) := by
  have mem : B ∈ p.blocks := List.mem_of_getElem? (show p.blocks[b]? = some B from hb)
  exact first_bound _ _ _ _ _ _ _ (row_lt hc (h.rows b B hb first fi hf)) actual cost a0 cost0
    (fun d => (cap d).trans (fit B mem first fi hf _ d)) bound

variable {X J : Type} [Fintype X] [Fintype J]

theorem Ends.checked (h : Ends u q p guard) (hq : q ≤ 28)
    (g : Program X) (v e : ℕ → X → ℚ)
    (w0 : ∀ L s x, L < 11 → 0 ≤ g.w L s x) (init0 : ∀ s, 0 ≤ g.init s)
    (rows : ∀ L, L < 11 → ∀ s, ∃ a : Row X J,
      a.Check (g.w L s) (g.mark L s) (v (L+1)) (e (L+1)) (v L s) (e L s))
    (terminal : ∀ s, ∃ flag c, (flag = 0 ∨ flag = 4) ∧ c ≤ 12 ∧
      g.guard s ≤ guard flag c * 2^200 ∧
      scale 11 c * (last p flag c).1 ≤ v 11 s ∧ scale 11 c * (last p flag c).2 ≤ e 11 s)
    (legal : ∀ s, g.init s ≠ 0 → g.count s ≤ q)
    (mass : ∀ c ≤ 28, ∑ s with g.count s = c, g.init s = (binomial u q c : ℚ))
    (cost : ∀ s, g.init s ≠ 0 → e 0 s ≤
      scale 0 (g.count s) * (qat p.outputVec (index 0 (g.count s))).2) : g.Checked p J v e := by
  refine ⟨by rwa [h.blocks],init0,?_,?_,by rwa [h.blocks],h.first_support hq legal,
    h.first_entry init0 mass cost⟩
  · intro s
    rw [h.blocks]
    obtain ⟨f,c,ok,hc,b,t,_⟩ := terminal s
    exact b.trans ((h.last_bound ok hc).1.trans t)
  intro s
  rw [h.blocks]
  obtain ⟨f,c,ok,hc,_,_,t⟩ := terminal s
  rwa [(h.last_bound ok hc).2] at t

#print axioms Ends.mix
#print axioms Ends.checked
end Boundary
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
