import Uniform2752QuietReplace

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752QuietPairSum.pair_sum_le` (same argument); changes: the moment functional is replaced by an arbitrary test
function `F` of the site vector that is nonnegative and, in each of the two slots, flat off `c` and `regions c`, at least its value
at `c + 1` on `regions c`, and at `c` at least its value at `c + 1` (the hypotheses of `replace_slot`), so the exact fee shape and the
histograms can be used instead of the second moment.
Statement first. `pair_group_le`: for `A q` pairwise disjoint, `U = univ.biUnion A`, `(B q).card ≤ Mb` with `Bounds` at `c` for every `q`,
`U.card ≤ MU` with `Bounds` at `c`, slots `h1 ≠ h2` and sites `e0` elsewhere:
`∑ q, ∑ a ∈ A q, ∑ b ∈ B q, F (update (update e0 h1 (site a)) h2 (site b)) ≤
  Mb * MU * ∑ s1, ∑ s2, fill c aU qU s1 * fill c aB qB s2 * F (update (update e0 h1 s1) h2 s2)`.
The hypotheses are jointly satisfiable (for example `F` constant, all sets empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H X P : Type} [Fintype H] [DecidableEq H] [DecidableEq X] [Fintype P]

theorem pair_group_le (p : X → Path) (A B : P → Finset X)
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset P)) A)
    (Mb MU : ℚ) (hMb : 0 ≤ Mb) (c : Site) (aB qB aU qU : ℚ)
    (hfB : ∀ s, 0 ≤ fill c aB qB s)
    (hBc : ∀ q, ((B q).card : ℚ) ≤ Mb)
    (hB : ∀ q, Bounds c (distribution p (B q) Mb c) aB qB)
    (hUc : ((univ.biUnion A).card : ℚ) ≤ MU)
    (hU : Bounds c (distribution p (univ.biUnion A) MU c) aU qU)
    (h1 h2 : H) (h12 : h1 ≠ h2) (e0 : H → Site) (F : (H → Site) → ℚ) (hF : ∀ e, 0 ≤ F e)
    (hflat1 : ∀ e s, s ≠ c → s ∉ regions c →
      F (Function.update e h1 s) = F (Function.update e h1 (c + 1)))
    (hmono1 : ∀ e, ∀ v ∈ regions c, F (Function.update e h1 (c + 1)) ≤ F (Function.update e h1 v))
    (hcen1 : ∀ e, F (Function.update e h1 (c + 1)) ≤ F (Function.update e h1 c))
    (hflat2 : ∀ e s, s ≠ c → s ∉ regions c →
      F (Function.update e h2 s) = F (Function.update e h2 (c + 1)))
    (hmono2 : ∀ e, ∀ v ∈ regions c, F (Function.update e h2 (c + 1)) ≤ F (Function.update e h2 v))
    (hcen2 : ∀ e, F (Function.update e h2 (c + 1)) ≤ F (Function.update e h2 c)) :
    ∑ q, ∑ a ∈ A q, ∑ b ∈ B q,
        F (Function.update (Function.update e0 h1 ((p a).site 44)) h2 ((p b).site 44)) ≤
      Mb * MU * ∑ s1, ∑ s2, fill c aU qU s1 * fill c aB qB s2 *
        F (Function.update (Function.update e0 h1 s1) h2 s2) := by
  set Ψ0 : Site → ℚ := fun t => ∑ s, fill c aB qB s *
    F (Function.update (Function.update e0 h1 t) h2 s) with hΨ0
  have inner : ∀ q, ∀ a ∈ A q, ∑ b ∈ B q,
      F (Function.update (Function.update e0 h1 ((p a).site 44)) h2 ((p b).site 44)) ≤
      Mb * Ψ0 ((p a).site 44) := by
    intro q a _
    have := replace_slot p (B q) Mb (hBc q) c aB qB (hB q)
      (fun s => F (Function.update (Function.update e0 h1 ((p a).site 44)) h2 s))
      (hF _) (fun s h1' h2' => hflat2 _ s h1' h2') (fun v hv => hmono2 _ v hv) (hcen2 _)
    exact this
  have step1 : ∑ q, ∑ a ∈ A q, ∑ b ∈ B q,
      F (Function.update (Function.update e0 h1 ((p a).site 44)) h2 ((p b).site 44)) ≤
      ∑ q, ∑ a ∈ A q, Mb * Ψ0 ((p a).site 44) :=
    sum_le_sum fun q _ => sum_le_sum fun a ha => inner q a ha
  have step2 : ∑ q, ∑ a ∈ A q, Mb * Ψ0 ((p a).site 44) =
      ∑ a ∈ univ.biUnion A, Mb * Ψ0 ((p a).site 44) :=
    (sum_biUnion hdis).symm
  have hcomm : ∀ t s, Function.update (Function.update e0 h1 t) h2 s =
      Function.update (Function.update e0 h2 s) h1 t := fun t s =>
    Function.update_comm h12 t s e0
  have hΨn : ∀ t, 0 ≤ Ψ0 t := fun t =>
    sum_nonneg fun s _ => mul_nonneg (hfB s) (hF _)
  have hfl : ∀ t, t ≠ c → t ∉ regions c → Ψ0 t = Ψ0 (c + 1) := by
    intro t ht1 ht2
    refine sum_congr rfl fun s _ => ?_
    rw [hcomm t s, hcomm (c + 1) s, hflat1 _ t ht1 ht2]
  have hmo : ∀ v ∈ regions c, Ψ0 (c + 1) ≤ Ψ0 v := by
    intro v hv
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hfB s)
    rw [hcomm v s, hcomm (c + 1) s]
    exact hmono1 _ v hv
  have hce : Ψ0 (c + 1) ≤ Ψ0 c := by
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hfB s)
    rw [hcomm c s, hcomm (c + 1) s]
    exact hcen1 _
  have outer := replace_slot p (univ.biUnion A) MU hUc c aU qU hU Ψ0 (hΨn _) hfl hmo hce
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = Mb * ∑ a ∈ univ.biUnion A, Ψ0 ((p a).site 44) := by rw [mul_sum]
    _ ≤ Mb * (MU * ∑ t, fill c aU qU t * Ψ0 t) := mul_le_mul_of_nonneg_left outer hMb
    _ = Mb * MU * ∑ s1, ∑ s2, fill c aU qU s1 * fill c aB qB s2 *
        F (Function.update (Function.update e0 h1 s1) h2 s2) := by
      have hs : ∑ t, fill c aU qU t * Ψ0 t = ∑ s1, ∑ s2, fill c aU qU s1 * fill c aB qB s2 *
          F (Function.update (Function.update e0 h1 s1) h2 s2) := by
        refine sum_congr rfl fun t _ => ?_
        simp only [hΨ0]
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by ring
      rw [hs]
      ring

#print axioms pair_group_le
end
end Short2755.Primary.RootGame.Alias29.Reentry
