import Uniform2752InteriorHistoryScale

/-! Scale only the first block. The constituent physical steps retain
their exact continuation and side fees. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Bands.Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue

variable {X : Type} [Fintype X] {p : Inputs} {phys : PhysicalRow}
    {H : ℕ → ℕ → ℕ → ℚ} {a : ℕ → X → Address} {g : Program X}
    {i : Fin 11} {r : ℚ} {s : X}

theorem scaled_inactive (b : ℕ) (dead : ∀ x, g.w b s x = 0) :
    PhysicalDate phys H p (scaled g i r) a b s :=
  .inactive (fun x => by simp [scaled,dead x])

theorem scaled_other {b : ℕ} (ne : b ≠ i.val) (date : PhysicalDate phys H p g a b s) :
    PhysicalDate phys H p (scaled g i r) a b s := by
  have eq : (scaled g i r).w b s = g.w b s := by funext x; simp [scaled,ne]
  cases date with
  | inactive dead => exact scaled_inactive b dead
  | ordinary ad atB nd hf ord un src plain step up =>
    exact .ordinary ad atB nd hf ord un src plain step (by rw [eq]; exact up)
  | first ad atB nd hf fst hc r0 cap steps up =>
    exact .first ad atB nd hf fst hc r0 cap steps (by rw [eq]; exact up)

theorem scaled_first {B : BlockIn} {fi : FlagIn} {c : ℕ}
    {rate : ℕ → ℚ} {w : Change → X → ℚ} (pos : 0 < r)
    (ad : a i.val s = ⟨0,fi.f,c⟩)
    (atB : p.blocks[10-i.val]? = some B) (nd : (B.flags.map FlagIn.f).Nodup)
    (hf : fi ∈ B.flags) (fst : B.first = true) (hc : c ≤ 28)
    (r0 : ∀ d ∈ alternatives p i.val fi, 0 ≤ rate d.1)
    (cap : ∀ d, rate d ≤ r * H fi.f (index i.val c) d)
    (steps : ∀ d op W, ChangeSource (p.stateAt (i.val+1)).1 (p.stateAt (i.val+1)).2 fi d op W →
      Nonempty (PhysicalStep phys p a i.val c fi op W (w (d,qadvance op W fi.f)) (g.mark i.val s)))
    (up : ∀ x, g.w i.val s x ≤ scale i.val c * mixture (alternatives p i.val fi) rate w x) :
    PhysicalDate phys H p (scaled g i r) a i.val s := by
  refine .first (rate := fun d => rate d / r) (w := w) ad atB nd hf fst hc
    (fun d hd => div_nonneg (r0 d hd) pos.le) ?_ steps ?_
  · intro d
    rw [div_le_iff₀ pos,mul_comm]
    exact cap d
  · intro x
    rw [mixture_scaled, ← mul_div_assoc]
    simpa only [scaled,if_pos rfl] using div_le_div_of_nonneg_right (up x) pos.le

#print axioms scaled_inactive
#print axioms scaled_other
#print axioms scaled_first
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
