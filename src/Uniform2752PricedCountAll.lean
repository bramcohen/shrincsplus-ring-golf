import Uniform2754CallsSearch
import Uniform2754Shortage
import Alias29Shortage
import Alias29Scan
import Uniform2752Bridge

/-! Statement and proofs; built by the lead before landing.

The error count `errG` of the priced layer-0 trees for ALL THREE owner widths `u = 16, 32, 64`
(`Uniform2754.Calls.shape .w16/.w32/.w64 = Uniform2754.Owner.shape4/5/6`), by route B: no new kernel check, only the landed
certificates `Uniform2754.Shortage.root, first, second, third, fourth, owner16, owner32, owner64` and `Uniform2754.Shortage.zero`
(`Uniform2754Shortage.lean:13-43`). It supersedes `Uniform2752.PricedCount` (`errF`, width 16 only): the consumer of the owner row
(`OwnerLink2`, `goodn_fits_of_eq`, `Uniform2752OwnerRowGen`'s `hfit`) needs `¬ Goodn`, which `Alias29PortAll.good_fail` bounds by `errG`.

* `errG_join`, `errG_tip`, `errG_branch`, `errG_owner`: the unfolding of `errG` (`Alias29PortAll.lean:255`) on a join `Owner.branch b n s := join b n s s`
  (equal children): `errG κ (branch b n s) = 2 * errG κ s + (short b s.cap n + (2 * s.cap) ^ 2 * κ)`, with `short b m n = pT (Fin (2 ^ b)) m m n`
  (`Uniform2754.Shortage.short`); the zero-width pair of `ownerShape u` likewise (leaves `tip 5`, half cap `mHalfCap u`, cap `ownerCap u`).
* `errG_w16`, `errG_w32`, `errG_w64`: `errG κ (Calls.shape w) = (the nested sum of `Shortage.short`, root first, weight 2 per level) + C_w * κ` for every
  real `κ`, with `C_16 = 451403260`, `C_32 = 444905532`, `C_64 = 446205820` (python3: `Σ 2 ^ k * (2 * m_k) ^ 2` over the child caps
  `9667, 2319, 1183, 616, 25, 5` / `9667, 2319, 1183, 162, 274, 17, 5` / `9667, 2319, 1183, 162, 77, 211, 15, 5`); `sq_w16/32/64` check
  `Alias29.Shortage.sq (Calls.shape w) = C_w` by `decide +kernel`, and `errG_eq_loss` is the route-B identity
  `errG (1 / 2 ^ 126) (Calls.shape w) = Uniform2754.Shortage.loss 722181 (profile w.owners) + sq (Calls.shape w) * (1 / 2 ^ 126)`.
* `errG_w16_le`, `errG_w32_le`, `errG_w64_le`: `errG (1 / 2 ^ 126) (Calls.shape w) ≤ X_w / 2 ^ 36` with `X_16 = 39`, `X_32 = 17`, `X_64 = 27`
  (the weights are `1, 2, 4, 8, 16, 32`; widths 16: `(1 + 2 + 4) * 1023 / 2 ^ 46 + 8 * 1023 / 2 ^ 44 = 39 * 1023 / 2 ^ 46`; width 32:
  `(1 + 2 + 4 + 8) * 1023 / 2 ^ 46 + 16 * 1023 / 2 ^ 49 = 17 * 1023 / 2 ^ 46`; width 64: `15 * 1023 / 2 ^ 46 + 16 * 1023 / 2 ^ 47 + 32 * 1023 / 2 ^ 49
  = 27 * 1023 / 2 ^ 46`; the factor `1023 / 1024` leaves room for `C_w / 2 ^ 126 < 2 ^ -97`; zero-width joins cost `0` by `Shortage.zero`).
  `errG_le_all`: all three are `≤ 39 / 2 ^ 36`.
* `errG_fits_all`: `errG (1 / 2 ^ 126) (Calls.shape w) + 1 / 2 ^ 80 ≤ (Uniform2752.Bridge.loss 0 : ℝ)` (`loss 0 = 39 / 2 ^ 36 + 1 / 2 ^ 80`,
  `Uniform2752Bridge.lean:42`) for each width: fits with `0 / 2 ^ 36` (w16), `22 / 2 ^ 36` (w32), `12 / 2 ^ 36` (w64) to spare.
* `goodn_le_errG`: for every width, `pr (¬ Goodn merkleNodeOf rsd (Calls.shape w)) ≤ errG (1 / 2 ^ 126) (Calls.shape w)` from `good_fail`
  with `share_merkle`, `wfb_sound` and `Alias29.Shortage.balanced` (`wfb` and `bits` of the three trees are checked by `decide +kernel`).
* `goodn_fits_shape`, `goodn_fits_of_eq_shape`: the exact `hfit` of `Uniform2752OwnerRowGen`,
  `pr (fun o : Orc Node Ans a => ¬ Goodn merkleNodeOf rsd a o) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ)`, for `a = Calls.shape w`
  (the second with `ea : a = Calls.shape w`, in the form of `goodn_fits_of_eq`).

Namespace: new, `Uniform2752.PricedCountAll`. Constants that stay literals: the caps, widths and root `722181` of the 2,754 line, `κ = 1 / 2 ^ 126`;
none is a function of the scan count. Named hypotheses: none.

Joint satisfiability: every theorem is a consequence of landed facts (`Shortage.root ... owner64`, `Shortage.zero`, `share_merkle`) and closed
numerals; no hypothesis is added. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Uniform2752.PricedCountAll
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps ShrincsGolfCandidate.Match.Shp
open scoped Classical

theorem errG_tip (κ : ℝ) (r : ℕ) : errG κ (Shp.tip r) = 0 := rfl

theorem errG_join (κ : ℝ) (b n : ℕ) (l r : Shp) :
    errG κ (Shp.join b n l r) =
      errG κ l + errG κ r + (Uniform2754.Shortage.short b l.cap n + ((2 * l.cap : ℕ) : ℝ) ^ 2 * κ) := rfl

theorem errG_branch (κ : ℝ) (b n m : ℕ) (s : Shp) (hm : s.cap = m) :
    errG κ (Uniform2754.Owner.branch b n s) =
      2 * errG κ s + (Uniform2754.Shortage.short b m n + (2 * (m : ℝ)) ^ 2 * κ) := by
  subst hm
  unfold Uniform2754.Owner.branch
  rw [errG_join]
  push_cast
  ring

theorem errG_owner (κ : ℝ) (u : ℕ) :
    errG κ (Uniform2754.Owner.ownerShape u) =
      2 * (Uniform2754.Shortage.short 0 5 (Uniform2754.Owner.mHalfCap u) + (2 * (5 : ℝ)) ^ 2 * κ) +
        (Uniform2754.Shortage.short 0 (Uniform2754.Owner.mHalfCap u) (Uniform2754.Owner.ownerCap u) +
          (2 * ((Uniform2754.Owner.mHalfCap u : ℕ) : ℝ)) ^ 2 * κ) := by
  show errG κ (Shp.join 0 (Uniform2754.Owner.ownerCap u)
      (Shp.join 0 (Uniform2754.Owner.mHalfCap u) (Shp.tip 5) (Shp.tip 5))
      (Shp.join 0 (Uniform2754.Owner.mHalfCap u) (Shp.tip 5) (Shp.tip 5))) = _
  rw [errG_join, errG_join, errG_tip]
  simp only [Shp.cap]
  push_cast
  ring

theorem errG_w16 (κ : ℝ) :
    errG κ (Uniform2754.Calls.shape .w16) =
      (Uniform2754.Shortage.short 7 9667 722181 + 2 * (Uniform2754.Shortage.short 9 2319 9667 +
        2 * (Uniform2754.Shortage.short 9 1183 2319 + 2 * (Uniform2754.Shortage.short 8 616 1183 +
          2 * (Uniform2754.Shortage.short 0 25 616 + 2 * Uniform2754.Shortage.short 0 5 25))))) +
        451403260 * κ := by
  have e1 : errG κ (Uniform2754.Owner.ownerShape 4) =
      2 * (Uniform2754.Shortage.short 0 5 25 + (2 * (5 : ℝ)) ^ 2 * κ) +
        (Uniform2754.Shortage.short 0 25 616 + (2 * ((25 : ℕ) : ℝ)) ^ 2 * κ) := errG_owner κ 4
  have e2 := errG_branch κ 8 1183 616 (Uniform2754.Owner.ownerShape 4) (by decide)
  have e3 := errG_branch κ 9 2319 1183 (Uniform2754.Owner.branch 8 1183 (Uniform2754.Owner.ownerShape 4)) (by decide)
  have e4 := errG_branch κ 9 9667 2319
    (Uniform2754.Owner.branch 9 2319 (Uniform2754.Owner.branch 8 1183 (Uniform2754.Owner.ownerShape 4))) (by decide)
  have e5 := errG_branch κ 7 722181 9667
    (Uniform2754.Owner.branch 9 9667 (Uniform2754.Owner.branch 9 2319
      (Uniform2754.Owner.branch 8 1183 (Uniform2754.Owner.ownerShape 4)))) (by decide)
  show errG κ (Uniform2754.Owner.branch 7 722181 (Uniform2754.Owner.branch 9 9667 (Uniform2754.Owner.branch 9 2319
      (Uniform2754.Owner.branch 8 1183 (Uniform2754.Owner.ownerShape 4))))) = _
  push_cast at e1 e2 e3 e4 e5
  linarith

theorem errG_w32 (κ : ℝ) :
    errG κ (Uniform2754.Calls.shape .w32) =
      (Uniform2754.Shortage.short 7 9667 722181 + 2 * (Uniform2754.Shortage.short 9 2319 9667 +
        2 * (Uniform2754.Shortage.short 9 1183 2319 + 2 * (Uniform2754.Shortage.short 4 162 1183 +
          2 * (Uniform2754.Shortage.short 8 274 162 + 2 * (Uniform2754.Shortage.short 0 17 274 +
            2 * Uniform2754.Shortage.short 0 5 17)))))) + 444905532 * κ := by
  have e1 : errG κ (Uniform2754.Owner.ownerShape 5) =
      2 * (Uniform2754.Shortage.short 0 5 17 + (2 * (5 : ℝ)) ^ 2 * κ) +
        (Uniform2754.Shortage.short 0 17 274 + (2 * ((17 : ℕ) : ℝ)) ^ 2 * κ) := errG_owner κ 5
  have e2 := errG_branch κ 8 162 274 (Uniform2754.Owner.ownerShape 5) (by decide)
  have e3 := errG_branch κ 4 1183 162 (Uniform2754.Owner.branch 8 162 (Uniform2754.Owner.ownerShape 5)) (by decide)
  have e4 := errG_branch κ 9 2319 1183
    (Uniform2754.Owner.branch 4 1183 (Uniform2754.Owner.branch 8 162 (Uniform2754.Owner.ownerShape 5))) (by decide)
  have e5 := errG_branch κ 9 9667 2319
    (Uniform2754.Owner.branch 9 2319 (Uniform2754.Owner.branch 4 1183
      (Uniform2754.Owner.branch 8 162 (Uniform2754.Owner.ownerShape 5)))) (by decide)
  have e6 := errG_branch κ 7 722181 9667
    (Uniform2754.Owner.branch 9 9667 (Uniform2754.Owner.branch 9 2319 (Uniform2754.Owner.branch 4 1183
      (Uniform2754.Owner.branch 8 162 (Uniform2754.Owner.ownerShape 5))))) (by decide)
  show errG κ (Uniform2754.Owner.branch 7 722181 (Uniform2754.Owner.branch 9 9667 (Uniform2754.Owner.branch 9 2319
      (Uniform2754.Owner.branch 4 1183 (Uniform2754.Owner.branch 8 162 (Uniform2754.Owner.ownerShape 5)))))) = _
  push_cast at e1 e2 e3 e4 e5 e6
  linarith

theorem errG_w64 (κ : ℝ) :
    errG κ (Uniform2754.Calls.shape .w64) =
      (Uniform2754.Shortage.short 7 9667 722181 + 2 * (Uniform2754.Shortage.short 9 2319 9667 +
        2 * (Uniform2754.Shortage.short 9 1183 2319 + 2 * (Uniform2754.Shortage.short 4 162 1183 +
          2 * (Uniform2754.Shortage.short 4 77 162 + 2 * (Uniform2754.Shortage.short 8 211 77 +
            2 * (Uniform2754.Shortage.short 0 15 211 + 2 * Uniform2754.Shortage.short 0 5 15))))))) +
        446205820 * κ := by
  have e1 : errG κ (Uniform2754.Owner.ownerShape 6) =
      2 * (Uniform2754.Shortage.short 0 5 15 + (2 * (5 : ℝ)) ^ 2 * κ) +
        (Uniform2754.Shortage.short 0 15 211 + (2 * ((15 : ℕ) : ℝ)) ^ 2 * κ) := errG_owner κ 6
  have e2 := errG_branch κ 8 77 211 (Uniform2754.Owner.ownerShape 6) (by decide)
  have e3 := errG_branch κ 4 162 77 (Uniform2754.Owner.branch 8 77 (Uniform2754.Owner.ownerShape 6)) (by decide)
  have e4 := errG_branch κ 4 1183 162
    (Uniform2754.Owner.branch 4 162 (Uniform2754.Owner.branch 8 77 (Uniform2754.Owner.ownerShape 6))) (by decide)
  have e5 := errG_branch κ 9 2319 1183
    (Uniform2754.Owner.branch 4 1183 (Uniform2754.Owner.branch 4 162
      (Uniform2754.Owner.branch 8 77 (Uniform2754.Owner.ownerShape 6)))) (by decide)
  have e6 := errG_branch κ 9 9667 2319
    (Uniform2754.Owner.branch 9 2319 (Uniform2754.Owner.branch 4 1183 (Uniform2754.Owner.branch 4 162
      (Uniform2754.Owner.branch 8 77 (Uniform2754.Owner.ownerShape 6))))) (by decide)
  have e7 := errG_branch κ 7 722181 9667
    (Uniform2754.Owner.branch 9 9667 (Uniform2754.Owner.branch 9 2319 (Uniform2754.Owner.branch 4 1183
      (Uniform2754.Owner.branch 4 162 (Uniform2754.Owner.branch 8 77 (Uniform2754.Owner.ownerShape 6)))))) (by decide)
  show errG κ (Uniform2754.Owner.branch 7 722181 (Uniform2754.Owner.branch 9 9667 (Uniform2754.Owner.branch 9 2319
      (Uniform2754.Owner.branch 4 1183 (Uniform2754.Owner.branch 4 162 (Uniform2754.Owner.branch 8 77
        (Uniform2754.Owner.ownerShape 6))))))) = _
  push_cast at e1 e2 e3 e4 e5 e6 e7
  linarith

theorem sq_w16 : Alias29.Shortage.sq (Uniform2754.Calls.shape .w16) = 451403260 := by decide +kernel
theorem sq_w32 : Alias29.Shortage.sq (Uniform2754.Calls.shape .w32) = 444905532 := by decide +kernel
theorem sq_w64 : Alias29.Shortage.sq (Uniform2754.Calls.shape .w64) = 446205820 := by decide +kernel

/-- Route B: the error count is the shortage bill `loss` of the profile plus `sq / 2 ^ 126`. -/
theorem errG_eq_loss (w : Uniform2754.Calls.Width) :
    errG (1 / 2 ^ 126) (Uniform2754.Calls.shape w) =
      Uniform2754.Shortage.loss 722181 (Uniform2754.Shortage.profile w.owners) +
        (Alias29.Shortage.sq (Uniform2754.Calls.shape w) : ℝ) * (1 / 2 ^ 126) := by
  cases w with
  | w16 =>
    rw [sq_w16, errG_w16]
    change _ = (Uniform2754.Shortage.short 7 9667 722181 + 2 * (Uniform2754.Shortage.short 9 2319 9667 +
      2 * (Uniform2754.Shortage.short 9 1183 2319 + 2 * (Uniform2754.Shortage.short 8 616 1183 +
        2 * (Uniform2754.Shortage.short 0 25 616 + 2 * (Uniform2754.Shortage.short 0 5 25 + 2 * (0))))))) + _
    push_cast
    ring
  | w32 =>
    rw [sq_w32, errG_w32]
    change _ = (Uniform2754.Shortage.short 7 9667 722181 + 2 * (Uniform2754.Shortage.short 9 2319 9667 +
      2 * (Uniform2754.Shortage.short 9 1183 2319 + 2 * (Uniform2754.Shortage.short 4 162 1183 +
        2 * (Uniform2754.Shortage.short 8 274 162 + 2 * (Uniform2754.Shortage.short 0 17 274 +
          2 * (Uniform2754.Shortage.short 0 5 17 + 2 * (0)))))))) + _
    push_cast
    ring
  | w64 =>
    rw [sq_w64, errG_w64]
    change _ = (Uniform2754.Shortage.short 7 9667 722181 + 2 * (Uniform2754.Shortage.short 9 2319 9667 +
      2 * (Uniform2754.Shortage.short 9 1183 2319 + 2 * (Uniform2754.Shortage.short 4 162 1183 +
        2 * (Uniform2754.Shortage.short 4 77 162 + 2 * (Uniform2754.Shortage.short 8 211 77 +
          2 * (Uniform2754.Shortage.short 0 15 211 + 2 * (Uniform2754.Shortage.short 0 5 15 + 2 * (0))))))))) + _
    push_cast
    ring

theorem errG_w16_le : errG (1 / 2 ^ 126) (Uniform2754.Calls.shape .w16) ≤ (39 : ℝ) / 2 ^ 36 := by
  have z1 := Uniform2754.Shortage.zero 25 616 (by decide)
  have z2 := Uniform2754.Shortage.zero 5 25 (by decide)
  rw [errG_w16]
  linarith only [Uniform2754.Shortage.root, Uniform2754.Shortage.first, Uniform2754.Shortage.second,
    Uniform2754.Shortage.owner16, z1, z2]

theorem errG_w32_le : errG (1 / 2 ^ 126) (Uniform2754.Calls.shape .w32) ≤ (17 : ℝ) / 2 ^ 36 := by
  have z1 := Uniform2754.Shortage.zero 17 274 (by decide)
  have z2 := Uniform2754.Shortage.zero 5 17 (by decide)
  rw [errG_w32]
  linarith only [Uniform2754.Shortage.root, Uniform2754.Shortage.first, Uniform2754.Shortage.second,
    Uniform2754.Shortage.third, Uniform2754.Shortage.owner32, z1, z2]

theorem errG_w64_le : errG (1 / 2 ^ 126) (Uniform2754.Calls.shape .w64) ≤ (27 : ℝ) / 2 ^ 36 := by
  have z1 := Uniform2754.Shortage.zero 15 211 (by decide)
  have z2 := Uniform2754.Shortage.zero 5 15 (by decide)
  rw [errG_w64]
  linarith only [Uniform2754.Shortage.root, Uniform2754.Shortage.first, Uniform2754.Shortage.second,
    Uniform2754.Shortage.third, Uniform2754.Shortage.fourth, Uniform2754.Shortage.owner64, z1, z2]

theorem errG_le_all (w : Uniform2754.Calls.Width) :
    errG (1 / 2 ^ 126) (Uniform2754.Calls.shape w) ≤ (39 : ℝ) / 2 ^ 36 := by
  cases w with
  | w16 => exact errG_w16_le
  | w32 => exact errG_w32_le.trans (by norm_num)
  | w64 => exact errG_w64_le.trans (by norm_num)

/-- Each bound fits the layer-0 allowance of the candidate, in the shape of `err4_fits`. -/
theorem errG_fits_all (w : Uniform2754.Calls.Width) :
    errG (1 / 2 ^ 126) (Uniform2754.Calls.shape w) + 1 / 2 ^ 80 ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  have h : (Uniform2752.Bridge.loss 0 : ℚ) = 39 / 2 ^ 36 + 1 / 2 ^ 80 := rfl
  have h1 := errG_le_all w
  rw [h]
  push_cast
  linarith

theorem wfb_shape (w : Uniform2754.Calls.Width) : wfb (Uniform2754.Calls.shape w) = true := by
  cases w <;> decide +kernel

theorem bits_shape (w : Uniform2754.Calls.Width) : Alias29.Shortage.bits (Uniform2754.Calls.shape w) = true := by
  cases w <;> decide +kernel

/-- The shortage event of the lazy phase of the priced tree is bounded by `errG`, for every width. -/
theorem goodn_le_errG (w : Uniform2754.Calls.Width) :
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans (Uniform2754.Calls.shape w) =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd (Uniform2754.Calls.shape w) o) ≤
      errG (1 / 2 ^ 126) (Uniform2754.Calls.shape w) :=
  good_fail Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd _ Alias29.Shortage.share_merkle _
    (wfb_sound _ (wfb_shape w)) (Alias29.Shortage.balanced _ (bits_shape w))

/-- The `hfit` of `Uniform2752OwnerRowGen` for the priced tree of every width. -/
theorem goodn_fits_shape (w : Uniform2754.Calls.Width) :
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans (Uniform2754.Calls.shape w) =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd (Uniform2754.Calls.shape w) o) ≤
      ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  have h := errG_fits_all w
  refine (goodn_le_errG w).trans ?_
  have h80 : (0 : ℝ) ≤ 1 / 2 ^ 80 := by positivity
  linarith

/-- The same, for a tree `a` equal to `Calls.shape w` (the form of `goodn_fits_of_eq`). -/
theorem goodn_fits_of_eq_shape {a : Shp} (w : Uniform2754.Calls.Width) (ea : a = Uniform2754.Calls.shape w) :
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd a o) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  subst ea
  exact goodn_fits_shape w

#print axioms errG_branch
#print axioms errG_owner
#print axioms errG_w16
#print axioms errG_w32
#print axioms errG_w64
#print axioms sq_w16
#print axioms sq_w32
#print axioms sq_w64
#print axioms errG_eq_loss
#print axioms errG_w16_le
#print axioms errG_w32_le
#print axioms errG_w64_le
#print axioms errG_le_all
#print axioms errG_fits_all
#print axioms wfb_shape
#print axioms bits_shape
#print axioms goodn_le_errG
#print axioms goodn_fits_shape
#print axioms goodn_fits_of_eq_shape

end Uniform2752.PricedCountAll
