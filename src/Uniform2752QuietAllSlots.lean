import Uniform2752QuietLift
import Uniform2752QuietGroup
import Uniform2752QuietSplit

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `groupPhi` with every single and every pair replaced is a product measure over all slots, and its
rates can be lifted slot by slot.
Statement first. Let `Mh h * fill c (ah h) (ph h)` be the replacement weight of slot `h`: for `h ∈ Sg` it is `M h * fill c (a h) (q h)`,
for the first slot `h1 m` of an active pair it is `MU m * fill c (aU m) (qU m)` and for the second slot `h2 m` it is
`Mb m * fill c (aB m) (qB m)`, and the slots are partitioned by `Sg`, `h1`, `h2` (the hypotheses of `prod_split`).
`group_all`: `groupPhi … F Sg Mp = ∑ e, (∏ h, Mh h * fill c (ah h) (ph h) (e h)) * F e`.
`fill_nonneg`: `0 ≤ a`, `0 ≤ p`, `a + 6 p ≤ 1` give `0 ≤ fill x a p s`.
`group_lift`: for a `FlatFn` `F`, nonnegative `Mh`, nonnegative fills, and rates `ah ≤ a'`, `ph ≤ p'` with `a' + 6 p' ≤ 1`,
`∑ e, (∏ h, Mh h * fill c (ah h) (ph h) (e h)) * F e ≤ ∑ e, (∏ h, Mh h * fill c (a' h) (p' h) (e h)) * F e`.
The hypotheses are jointly satisfiable (for example `Sg = univ`, `Mp = ∅`, `ah = a'`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section

variable {H X K P : Type} [Fintype H] [DecidableEq H] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype P]

theorem fill_nonneg (x : Site) (a p : ℚ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hv : a + 6 * p ≤ 1) (s : Site) :
    0 ≤ fill x a p s := by
  unfold fill
  split_ifs <;> linarith

theorem group_all (p : X → Path) (c : Site) (Sg : Finset H) (S : H → Finset X)
    (M a q : H → ℚ) (Mp : Finset K) (h1 h2 : K → H) (A B : K → P → Finset X)
    (Mb MU aB qB aU qU : K → ℚ) (F : (H → Site) → ℚ) (Mh ah ph : H → ℚ)
    (hS : ∀ h ∈ Sg, Mh h = M h ∧ ah h = a h ∧ ph h = q h)
    (hf1 : ∀ m ∈ Mp, Mh (h1 m) = MU m ∧ ah (h1 m) = aU m ∧ ph (h1 m) = qU m)
    (hf2 : ∀ m ∈ Mp, Mh (h2 m) = Mb m ∧ ah (h2 m) = aB m ∧ ph (h2 m) = qB m)
    (hpart : ∀ h, h ∈ Sg ∨ (∃ m ∈ Mp, h = h1 m) ∨ (∃ m ∈ Mp, h = h2 m))
    (hi1 : ∀ m ∈ Mp, ∀ m' ∈ Mp, h1 m = h1 m' → m = m')
    (hi2 : ∀ m ∈ Mp, ∀ m' ∈ Mp, h2 m = h2 m' → m = m')
    (hd1 : ∀ m ∈ Mp, ∀ j ∈ Sg, h1 m ≠ j) (hd2 : ∀ m ∈ Mp, ∀ j ∈ Sg, h2 m ≠ j)
    (hd12 : ∀ m ∈ Mp, ∀ m' ∈ Mp, h1 m ≠ h2 m') :
    groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F Sg Mp =
      ∑ e : H → Site, (∏ h, Mh h * fill c (ah h) (ph h) (e h)) * F e := by
  unfold groupPhi
  refine sum_congr rfl fun e _ => ?_
  rw [Uniform2754.ChainDetailed.Product.prod_split Sg Mp h1 h2
    (fun h => Mh h * fill c (ah h) (ph h) (e h)) hpart hi1 hi2 hd1 hd2 hd12]
  have hA : ∏ h ∈ Sg, hybW p S M c a q Sg h (e h) =
      ∏ h ∈ Sg, Mh h * fill c (ah h) (ph h) (e h) := by
    refine prod_congr rfl fun h hh => ?_
    obtain ⟨e1, e2, e3⟩ := hS h hh
    simp only [hybW, if_pos hh, e1, e2, e3]
  have hB : ∏ m ∈ Mp, pairW p A B Mb MU aB qB aU qU c Mp m (e (h1 m)) (e (h2 m)) =
      ∏ m ∈ Mp, (Mh (h1 m) * fill c (ah (h1 m)) (ph (h1 m)) (e (h1 m)) *
        (Mh (h2 m) * fill c (ah (h2 m)) (ph (h2 m)) (e (h2 m)))) := by
    refine prod_congr rfl fun m hm => ?_
    obtain ⟨a1, a2, a3⟩ := hf1 m hm
    obtain ⟨b1, b2, b3⟩ := hf2 m hm
    simp only [pairW, if_pos hm, a1, a2, a3, b1, b2, b3]
    ring
  rw [hA, hB]

theorem group_lift (c : Site) (F : (H → Site) → ℚ) (hFl : FlatFn c F) (Mh ah ph a' p' : H → ℚ)
    (hM : ∀ h, 0 ≤ Mh h) (hf : ∀ h s, 0 ≤ fill c (ah h) (ph h) s)
    (ha' : ∀ h, 0 ≤ a' h) (hp' : ∀ h, 0 ≤ p' h) (hv' : ∀ h, a' h + 6 * p' h ≤ 1)
    (haa : ∀ h, ah h ≤ a' h) (hpp : ∀ h, ph h ≤ p' h) :
    ∑ e : H → Site, (∏ h, Mh h * fill c (ah h) (ph h) (e h)) * F e ≤
      ∑ e : H → Site, (∏ h, Mh h * fill c (a' h) (p' h) (e h)) * F e := by
  refine prod_mono (fun h s => Mh h * fill c (ah h) (ph h) s)
    (fun h s => Mh h * fill c (a' h) (p' h) s) (fun h s => mul_nonneg (hM h) (hf h s))
    (fun h s => mul_nonneg (hM h) (fill_nonneg c _ _ (ha' h) (hp' h) (hv' h) s)) F ?_
  intro h e0
  have key := fill_lift c (ah h) (a' h) (ph h) (p' h) (haa h) (hpp h)
    (fun s => F (Function.update e0 h s)) (fun v hv => hFl.mono e0 h v hv) (hFl.cen e0 h)
  have e1 : ∀ (u v : ℚ), ∑ s, Mh h * fill c u v s * F (Function.update e0 h s) =
      Mh h * ∑ s, fill c u v s * F (Function.update e0 h s) := by
    intro u v
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  show ∑ s, Mh h * fill c (ah h) (ph h) s * F (Function.update e0 h s) ≤
    ∑ s, Mh h * fill c (a' h) (p' h) s * F (Function.update e0 h s)
  rw [e1, e1]
  exact mul_le_mul_of_nonneg_left key (hM h)

#print axioms group_all
#print axioms group_lift
end
end Short2755.Primary.RootGame.Alias29.Reentry
