import Uniform2754HighSourceCensusRate
import Uniform2754HighSourceOrderedEventSites
/-!
No alias is possible for a short fibre (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

The model's `frate u t = ceil (u 2^t / 2049) / (u 2^t)` is `0` while `u 2^t <= 1024`.  Here the geometry behind that `0`, and the comparison with `rateWide`:

* `site_lt_small` : `width k * 2^t <= 1024` puts every site at date `t` in `[0, width k * 2^t)` (the start owner is `< width k`, the window of `t` free bits `< 2^t`, no wrap mod 2049).
* `step_small` / `mem_parents_small` : among sites `< 1024`, `step w b = step s b'` forces `w = s`; so the only parent of a site `step s b'` below `1024` is `s` itself (the other parent is `>= 1024`).
* `wide_zero_res` / `wide_zero_arr` : (`width k * 2^t <= 1024`) a helper that is off the target's site at date `t` neither resolves day `t` nor is on the site at `t + 1`.  So the alias rows (`Sres`, `Sarr`) carry no mass on those dates.
* `frate`, `rateWide_eq_frate` : the model's rate and `rateWide k t = frate (width k) t` for `1024 < width k * 2^t`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

/-- The model's single background rate (`model_snapshot.py: frate`): `ceil (s / 2049) / s` with `s = u 2^t`, and `0` while `s <= 1024`. -/
def frate (u t : ℕ) : ℚ :=
  if u * 2 ^ t ≤ 1024 then 0 else (ceiling (u * 2 ^ t) : ℚ) / ((u * 2 ^ t : ℕ) : ℚ)

theorem rateWide_eq_frate (k : Fin 3) (t : ℕ) (h : 1024 < Event.width k * 2 ^ t) :
    rateWide k t = frate (Event.width k) t := by
  unfold frate rateWide
  rw [if_neg (by omega)]

theorem site_lt_small (k : Fin 3) (y : Ticket) (t : ℕ) (h : Event.width k * 2 ^ t ≤ 1024) :
    ((Event.path k y).site t).val < Event.width k * 2 ^ t := by
  have hw : 0 < Event.width k := (Event.limits k).1
  have hp := Reentry.position (Event.path k y) 0 t
  rw [Nat.zero_add] at hp
  have h0 : ((Event.path k y).site 0).val = y.1.1.val % Event.width k := rfl
  rw [h0] at hp
  have hs0 := Nat.mod_lt y.1.1.val hw
  have he := Reentry.small t (Reentry.read (Event.path k y) 0 t)
  have hlt : (y.1.1.val % Event.width k) * 2 ^ t +
      Reentry.encode t (Reentry.read (Event.path k y) 0 t) < Event.width k * 2 ^ t := by
    calc (y.1.1.val % Event.width k) * 2 ^ t + Reentry.encode t (Reentry.read (Event.path k y) 0 t)
        < (y.1.1.val % Event.width k) * 2 ^ t + 2 ^ t := by omega
      _ = (y.1.1.val % Event.width k + 1) * 2 ^ t := by ring
      _ ≤ Event.width k * 2 ^ t := Nat.mul_le_mul_right _ hs0
  rw [hp, Nat.mod_eq_of_lt (by omega)]
  exact hlt

theorem step_small {s w : Site} {b2 b' : Bool} (hs : s.val < 1024) (hw : w.val < 1024)
    (h : step w b2 = step s b') : w = s := by
  have h1 : (2 * w.val + b2.toNat) % 2049 = (2 * s.val + b'.toNat) % 2049 := Fin.val_eq_of_eq h
  have h2 := Bool.toNat_le b2
  have h3 := Bool.toNat_le b'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact Fin.ext (by omega)

theorem mem_parents_small {s w : Site} {b' : Bool} (hs : s.val < 1024) (hw : w.val < 1024)
    (hm : w ∈ parents (step s b')) : w = s := by
  unfold parents at hm
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hm
  rcases hm with ⟨_, h⟩ | ⟨_, h⟩
  · exact step_small hs hw h
  · exact step_small hs hw h

variable (k : Fin 3) (x : Ticket)

/-- With `width k * 2^t <= 1024` a helper off the site at date `t` cannot resolve day `t`. -/
theorem wide_zero_res (t : ℕ) (ht : Event.width k * 2 ^ t ≤ 1024) (y : Ticket)
    (hoff : ¬ onS k x y t) : ¬ resolves k x y t := by
  intro hr
  have hm := resolves_site_mem k x y t hr
  have hm' : (Event.path k y).site t ∈
      parents (step ((Event.path k x).site t) (!((Event.path k x).dir t))) := hm
  have hsx := site_lt_small k x t ht
  have hsy := site_lt_small k y t ht
  apply hoff
  exact mem_parents_small (by omega) (by omega) hm'

/-- With `width k * 2^t <= 1024` a helper off the site at date `t` is not on the site at `t + 1`. -/
theorem wide_zero_arr (t : ℕ) (ht : Event.width k * 2 ^ t ≤ 1024) (y : Ticket)
    (hoff : ¬ onS k x y t) : ¬ onS k x y (t + 1) := by
  intro hr
  have hm := arrive_site_mem k x y t hr
  rw [site_succ k x t] at hm
  have hsx := site_lt_small k x t ht
  have hsy := site_lt_small k y t ht
  apply hoff
  exact mem_parents_small (by omega) (by omega) hm

#print axioms rateWide_eq_frate
#print axioms wide_zero_res
#print axioms wide_zero_arr
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
