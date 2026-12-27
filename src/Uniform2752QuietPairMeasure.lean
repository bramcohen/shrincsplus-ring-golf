import Uniform2752QuietStep
import Uniform2752QuietPairRep

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the count measure of a coupled pair as a measure on pairs of sites, compared with the fill weights.
Statement first. `sum_count`: `∑ y ∈ B, g (site y) = ∑ s, cnt B s * g s`. `pairW`: the weight of a pair of slots (`Mb * MU * fill * fill` once
replaced, otherwise `∑ q, cnt (A q) s1 * cnt (B q) s2`). `pair_fiber`: for `G : Site → Site → ℚ`,
`∑ s1, ∑ s2, (∑ q, cnt (A q) s1 * cnt (B q) s2) * G s1 s2 = ∑ q, ∑ a ∈ A q, ∑ b ∈ B q, G (site a) (site b)`.
`pair_hin`: for `F` nonnegative and flat, monotone and centered in both slots, the prefix-coupled measure is at most the fill product:
`∑ s1, ∑ s2, (∑ q, cnt (A q) s1 * cnt (B q) s2) * F (update (update e0 h1 s1) h2 s2) ≤
  ∑ s1, ∑ s2, (Mb * MU * fill s1 * fill s2) * F (update (update e0 h1 s1) h2 s2)`, from `pair_group_le`.
The hypotheses are jointly satisfiable (for example all `A q`, `B q` empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section

variable {H X K P : Type} [Fintype H] [DecidableEq H] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype P]

theorem sum_count (p : X → Path) (B : Finset X) (g : Site → ℚ) :
    ∑ y ∈ B, g ((p y).site 44) = ∑ s, (countSite p B s : ℚ) * g s := by
  rw [← sum_fiberwise (s := B) (g := fun y => (p y).site 44)]
  apply sum_congr rfl
  intro s _
  rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2]), sum_const]
  simp [countSite, nsmul_eq_mul]

def pairW (p : X → Path) (A B : K → P → Finset X) (Mb MU aB qB aU qU : K → ℚ) (c : Site)
    (Rp : Finset K) (m : K) (s1 s2 : Site) : ℚ :=
  if m ∈ Rp then Mb m * MU m * fill c (aU m) (qU m) s1 * fill c (aB m) (qB m) s2
  else ∑ q, (countSite p (A m q) s1 : ℚ) * (countSite p (B m q) s2 : ℚ)

theorem pair_fiber (p : X → Path) (A B : P → Finset X) (G : Site → Site → ℚ) :
    ∑ s1, ∑ s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) * G s1 s2 =
      ∑ q, ∑ a ∈ A q, ∑ b ∈ B q, G ((p a).site 44) ((p b).site 44) := by
  have h1 : ∀ s1 s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) * G s1 s2 =
      ∑ q, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) := by
    intro s1 s2
    rw [sum_mul]
    exact sum_congr rfl fun q _ => by ring
  calc ∑ s1, ∑ s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) * G s1 s2
      = ∑ s1, ∑ s2, ∑ q, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) := by
        simp only [h1]
    _ = ∑ s1, ∑ q, ∑ s2, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) :=
        sum_congr rfl fun s1 _ => sum_comm
    _ = ∑ q, ∑ s1, ∑ s2, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) :=
        sum_comm
    _ = ∑ q, ∑ a ∈ A q, ∑ b ∈ B q, G ((p a).site 44) ((p b).site 44) := by
        refine sum_congr rfl fun q _ => ?_
        have h2 : ∀ s1, ∑ s2, (countSite p (A q) s1 : ℚ) * ((countSite p (B q) s2 : ℚ) * G s1 s2) =
            (countSite p (A q) s1 : ℚ) * ∑ b ∈ B q, G s1 ((p b).site 44) := by
          intro s1
          rw [← mul_sum]
          exact congrArg _ (sum_count p (B q) (fun s2 => G s1 s2)).symm
        simp only [h2]
        exact (sum_count p (A q) (fun s1 => ∑ b ∈ B q, G s1 ((p b).site 44))).symm

theorem pair_hin (p : X → Path) (A B : P → Finset X)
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
    ∑ s1, ∑ s2, (∑ q, (countSite p (A q) s1 : ℚ) * (countSite p (B q) s2 : ℚ)) *
        F (Function.update (Function.update e0 h1 s1) h2 s2) ≤
      ∑ s1, ∑ s2, (Mb * MU * fill c aU qU s1 * fill c aB qB s2) *
        F (Function.update (Function.update e0 h1 s1) h2 s2) := by
  rw [pair_fiber p A B (fun s1 s2 => F (Function.update (Function.update e0 h1 s1) h2 s2))]
  have hg := pair_group_le p A B hdis Mb MU hMb c aB qB aU qU hfB hBc hB hUc hU h1 h2 h12 e0 F hF
    hflat1 hmono1 hcen1 hflat2 hmono2 hcen2
  refine hg.trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun s1 _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s2 _ => by ring

#print axioms sum_count
#print axioms pair_fiber
#print axioms pair_hin
end
end Short2755.Primary.RootGame.Alias29.Reentry
