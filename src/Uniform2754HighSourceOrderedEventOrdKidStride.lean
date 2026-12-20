import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
Kids of consecutive parents in plain `cc`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports only OrdChainCoord (`cc`, `cc_step`, `cc_sh`, `sh`).
* `cc_step_sh` : `cc (step (sh x) b) = cc (step x b) + 2` : the kid of the next parent sits TWO further (stride 2).
* `kid_overlap` : `cc (step (sh x) true) = cc (step x false)` : the high kid of `sh x` has the cc of the low kid of `x`, so the kids of consecutive parents SHARE a site:
  a run of `n` consecutive parents has `n + 1` kids (at cc spacing 2), the Lean form of the stride-2 geometry.
* `cc_step_shiter` : `cc (step (sh^[n] x) b) = cc (step x b) + 2 * n`.
* `cc_kid_top` : the top kid of a run of `n + 1` parents `x, sh x, .., sh^[n] x`: `cc (step (sh^[n] x) true) = cc (step x false) + 2 * n - 2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open scoped Classical
noncomputable section

theorem cc_step_sh (x : Site) (b : Bool) : cc (step (sh x) b) = cc (step x b) + 2 := by
  rw [cc_step, cc_step, cc_sh]
  ring

theorem kid_overlap (x : Site) : cc (step (sh x) true) = cc (step x false) := by
  rw [cc_step, cc_step, cc_sh]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  ring

theorem cc_step_shiter (n : ℕ) (x : Site) (b : Bool) :
    cc (step (sh^[n] x) b) = cc (step x b) + 2 * (n : ZMod 2049) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', cc_step_sh, ih]
    push_cast
    ring

theorem cc_kid_top (n : ℕ) (x : Site) :
    cc (step (sh^[n] x) true) = cc (step x false) + 2 * (n : ZMod 2049) - 2 := by
  rw [cc_step_shiter]
  simp only [cc_step, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  ring

#print axioms cc_step_sh
#print axioms kid_overlap
#print axioms cc_step_shiter
#print axioms cc_kid_top

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
