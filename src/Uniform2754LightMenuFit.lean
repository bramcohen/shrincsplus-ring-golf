import Uniform2754LightMenuPeak

/-! UNTESTED. Fixing the four positive bases per group leaves one
independent integer inequality per tag. The fitted menu is pointwise
least among all menus with those bases covering the requested prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000

namespace FitMenu

def factor (q D : ℕ) (p : Menu) (h : Bool) (w : Window) :=
  let b := p (groupOf h w.k)
  D * b 0 ^ w.k * b 1 ^ w.x * b 2 ^ w.y * b 3 ^ w.z * S ^ (q-w.k-w.x-w.y-w.z)

def need (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (h : Bool) (w : Window) :=
  let n := factor q D p h w
  (f h w + n - 1) / n

def fit (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) : Menu :=
  fun g j => if j < 4 then p g j else field (need q D p f) q g j

def Positive (p : Menu) := ∀ g, ∀ j < 4, 0 < p g j

theorem need_le {q D : ℕ} {p : Menu} (f : Bool → Window → ℕ) (h : Bool) (w : Window)
    (pos : Positive p) (hd : 0 < D) (r : Menu)
    (same : ∀ g, ∀ j < 4, r g j = p g j) :
    need q D p f h w ≤ r (groupOf h w.k) (tag w) ↔ f h w ≤ D * P q r h true w := by
  have hp : 0 < factor q D p h w := by
    have h0 := pos (groupOf h w.k) 0 (by decide)
    have h1 := pos (groupOf h w.k) 1 (by decide)
    have h2 := pos (groupOf h w.k) 2 (by decide)
    have h3 := pos (groupOf h w.k) 3 (by decide)
    unfold factor S
    positivity
  have price : D * P q r h true w = r (groupOf h w.k) (tag w) * factor q D p h w := by
    simp only [P, tag, factor, same (groupOf h w.k) 0 (by decide), same (groupOf h w.k) 1 (by decide),
      same (groupOf h w.k) 2 (by decide), same (groupOf h w.k) 3 (by decide)]
    ac_rfl
  rw [price]
  simp only [need]
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
  omega

theorem fit_covers {q D : ℕ} {p : Menu} (f : Bool → Window → ℕ)
    (pos : Positive p) (hd : 0 < D) (h : Bool) (w : Window) (hw : domain q w) :
    f h w ≤ D * P q (fit q D p f) h true w := by
  apply (need_le f h w pos hd (fit q D p f) (fun g j hj => if_pos hj)).mp
  have ht : ¬ tag w < 4 := by unfold tag; omega
  rw [fit, if_neg ht]
  exact (field_le (need q D p f) q (groupOf h w.k) (tag w) _).mp le_rfl h w hw rfl rfl

theorem fit_le {q D : ℕ} {p : Menu} (f : Bool → Window → ℕ)
    (pos : Positive p) (hd : 0 < D) (r : Menu) (same : ∀ g, ∀ j < 4, r g j = p g j)
    (cover : ∀ h w, domain q w → f h w ≤ D * P q r h true w) :
    ∀ g j, fit q D p f g j ≤ r g j := by
  intro g j
  rw [fit]
  split
  · rename_i hj
    exact (same g j hj).symm.le
  · apply (field_le (need q D p f) q g j (r g j)).mpr
    intro h w hw hg hj
    rw [← hg, ← hj]
    exact (need_le f h w pos hd r same).mpr (cover h w hw)

#print axioms fit_covers
#print axioms fit_le
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
