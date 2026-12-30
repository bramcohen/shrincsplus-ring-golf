import Uniform2752LargeFirstReadPoints

/-! Ordinary menu membership supplies the guard exclusion and
distance tests for every ordinary point simultaneously. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
open Finset Contacts Donor UnionLaw
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {M : Type} {q h j : ℕ} (w : Path) (p : Tapes (Fin q))
    (date : M → ℕ) (e : M ↪ Fin q) (g : Fin h → Fin q) (δ : Fin h → Shift)
    (S : Finset ℕ) (T : ℕ → Terms) (m : S → Pick)
    (f : ↥(footprint w S m) → Fin q)
    (live : ∀ s ∈ S, s < 44) (mem : m ∈ plans w S j T)
    (hit : realizes p (footprint w S m) f)
    (shift : ∀ i, p.pos (g i) 44 - w.site 44 = 0 + siteOf (δ i))

include live mem hit shift in
theorem ordinary_not_guard (u : ↥(footprint w S m)) (time : u.val.1 = 44)
    (i : Fin h) : f u ≠ g i := by
  have h := footprint_guard live mem u.property time (site_offset (δ i))
  intro eq
  have atU := hit u
  rw [eq,time] at atU
  rw [time,← atU] at h
  exact h (guard_add w _ _ (shift i))

include live mem hit shift in
theorem dated_inj (inj : Function.Injective g)
    (clear : ∀ k, (date k,(p.pos (e k) (date k)).val) ∉ footprint w S m)
    (outside : ∀ k, date k = 44 → ∀ i, e k ≠ g i) :
    Function.Injective (fun u : Points M (footprint w S m) h =>
      (pointDate date u,pointLabel e f g u)) := by
  intro u v eq
  exact point_unique p date e f g inj (realizes_consistent hit) clear outside
    (ordinary_not_guard w p g δ S T m f live mem hit shift)
    hit u v (congrArg Prod.fst eq) (congrArg Prod.snd eq)

include mem hit shift in
theorem all_far (marks : ∀ k, distant w (date k) (p.pos (e k) (date k)).val)
    (u : Points M (footprint w S m) h) :
    distant w (pointDate date u) (p.pos (pointLabel e f g u) (pointDate date u)).val :=
  point_distant w p date e f g δ marks
    (fun v => (footprint_apart mem v.property).1) shift hit u

#print axioms dated_inj
#print axioms all_far
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Refresh
