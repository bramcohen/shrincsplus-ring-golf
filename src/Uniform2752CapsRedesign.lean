import Uniform2752CapSound

/-!
The changed join certificates of the redesign (`docs/reduction/FSOwnerRedesign2752.md`, "Two
nested prefixes"): owner offers 1150000 with children 12250/2640/1250, HT0 limits
1100000/11800/2540. For each row `(b, n, target, mn, zn, f, e)`, `byModulus b n (target−1) mn zn f e`
holds by `decide +kernel`, and `modulus_sound` gives `pT (Fin b) n n target ≤ 1023/2^(e+10)`.

`owner_joins` and `ht0_joins`: with multiplicities 1, 2, 4, 8 (owner, both depth-3 rows at 8) and
1, 2, 4 plus `23600·124/2^120` for incomplete HT0 residue blocks, the join sums are at most `1/8192`.
That the changed joins' failure event `G` is covered by this sum (the union over the join sites)
is a fact of the search model, not proved here.
-/
namespace Uniform2752.CapsRedesign
open ShrincsGolfCandidate.Match.Num.Cap2752
open ShrincsGolfCandidate.Match
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem certO0 : byModulus 128 12250 1149999 754068 4068 373 40 = true := by decide +kernel
theorem joinO0 : pT (Fin 128) 12250 12250 1150000 ≤ 1023 / 2 ^ (40 + 10) :=
  modulus_sound 128 12250 1149999 754068 4068 373 40 (by decide) certO0
theorem certO1 : byModulus 512 2640 12249 29669 3826 95 40 = true := by decide +kernel
theorem joinO1 : pT (Fin 512) 2640 2640 12250 ≤ 1023 / 2 ^ (40 + 10) :=
  modulus_sound 512 2640 12249 29669 3826 95 40 (by decide) certO1
theorem certO2 : byModulus 512 1250 2639 12814 3680 95 29 = true := by decide +kernel
theorem joinO2 : pT (Fin 512) 1250 1250 2640 ≤ 1023 / 2 ^ (29 + 10) :=
  modulus_sound 512 1250 2639 12814 3680 95 29 (by decide) certO2
theorem certO3 : byModulus 256 616 1249 12960 3630 95 17 = true := by decide +kernel
theorem joinO3 : pT (Fin 256) 616 616 1250 ≤ 1023 / 2 ^ (17 + 10) :=
  modulus_sound 256 616 1249 12960 3630 95 17 (by decide) certO3
theorem certO4 : byModulus 16 162 1249 84098 3810 95 24 = true := by decide +kernel
theorem joinO4 : pT (Fin 16) 162 162 1250 ≤ 1023 / 2 ^ (24 + 10) :=
  modulus_sound 16 162 1249 84098 3810 95 24 (by decide) certO4
theorem certH0 : byModulus 124 11800 1099999 747027 4068 369 40 = true := by decide +kernel
theorem joinH0 : pT (Fin 124) 11800 11800 1100000 ≤ 1023 / 2 ^ (40 + 10) :=
  modulus_sound 124 11800 1099999 747027 4068 369 40 (by decide) certH0
theorem certH1 : byModulus 512 2540 11799 25827 3898 95 25 = true := by decide +kernel
theorem joinH1 : pT (Fin 512) 2540 2540 11800 ≤ 1023 / 2 ^ (25 + 10) :=
  modulus_sound 512 2540 11799 25827 3898 95 25 (by decide) certH1
theorem certH2 : byModulus 512 1214 2539 12081 3719 95 19 = true := by decide +kernel
theorem joinH2 : pT (Fin 512) 1214 1214 2540 ≤ 1023 / 2 ^ (19 + 10) :=
  modulus_sound 512 1214 2539 12081 3719 95 19 (by decide) certH2

/-- **The owner join sum** is at most `1/8192`. -/
theorem owner_joins :
    pT (Fin 128) 12250 12250 1150000 + 2 * pT (Fin 512) 2640 2640 12250 +
      4 * pT (Fin 512) 1250 1250 2640 +
      8 * (pT (Fin 256) 616 616 1250 + pT (Fin 16) 162 162 1250) ≤ 1 / 8192 := by
  have h0 := joinO0; have h1 := joinO1; have h2 := joinO2; have h3 := joinO3; have h4 := joinO4
  norm_num at h0 h1 h2 h3 h4 ⊢
  linarith

/-- **The HT0 join sum**, with the incomplete residue blocks, is at most `1/8192`. -/
theorem ht0_joins :
    pT (Fin 124) 11800 11800 1100000 + 2 * pT (Fin 512) 2540 2540 11800 +
      4 * pT (Fin 512) 1214 1214 2540 + 23600 * 124 / 2^120 ≤ (1 / 8192 : ℝ) := by
  have h0 := joinH0; have h1 := joinH1; have h2 := joinH2
  norm_num at h0 h1 h2 ⊢
  linarith

end Uniform2752.CapsRedesign
