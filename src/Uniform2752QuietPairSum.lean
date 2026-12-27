import Uniform2752QuietSlotSum

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the coupled-pair sum at fixed sites of all other slots.
Statement first. `pair_sum_le`: let `A B : P → Finset X` with `A p` pairwise disjoint, `U = univ.biUnion A`, slots `h1 ≠ h2`, sites `e`.
If `0 ≤ Mb`, `fill x aB qB ≥ 0`, `(B p).card ≤ Mb` and `Bounds x (distribution p' (B p) Mb x) aB qB` for every `p`, and `U.card ≤ MU` with
`Bounds x (distribution p' U MU x) aU qU`, then
`∑ p, ∑ a ∈ A p, ∑ b ∈ B p, momentAt x (update (update e h1 (site a)) h2 (site b)) d ≤
  Mb * MU * ∑ s1, ∑ s2, fill x aU qU s1 * fill x aB qB s2 * momentAt x (update (update e h1 s1) h2 s2) d`.
The second member is bounded for every prefix by the same fill weights, so the dependence on the prefix disappears; the first
members are summed over the union, which is where the quiet row of `coupled_union_row` enters (the mass `MU` carries the
39/40 factor that a cover by prefixes loses).
The hypotheses are jointly satisfiable (for example all `A p`, `B p` empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section

variable {H X P : Type} [Fintype H] [DecidableEq H] [DecidableEq X] [Fintype P]

theorem pair_sum_le (p : X → Path) (A B : P → Finset X)
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset P)) A)
    (Mb MU : ℚ) (hMb : 0 ≤ Mb) (x : Site) (aB qB aU qU : ℚ) (hfB : ∀ s, 0 ≤ fill x aB qB s)
    (e : H → Site) (h1 h2 : H) (h12 : h1 ≠ h2)
    (hBc : ∀ q, ((B q).card : ℚ) ≤ Mb)
    (hB : ∀ q, Bounds x (distribution p (B q) Mb x) aB qB)
    (hUc : ((univ.biUnion A).card : ℚ) ≤ MU)
    (hU : Bounds x (distribution p (univ.biUnion A) MU x) aU qU) (d : ℕ) :
    ∑ q, ∑ a ∈ A q, ∑ b ∈ B q,
        momentAt x (Function.update (Function.update e h1 ((p a).site 44)) h2 ((p b).site 44)) d ≤
      Mb * MU * ∑ s1, ∑ s2, fill x aU qU s1 * fill x aB qB s2 *
        momentAt x (Function.update (Function.update e h1 s1) h2 s2) d := by
  set Ψ : Site → ℚ := fun t => Mb * ∑ s, fill x aB qB s *
    momentAt x (Function.update (Function.update e h1 t) h2 s) d with hΨ
  have inner : ∀ q, ∀ a ∈ A q, ∑ b ∈ B q,
      momentAt x (Function.update (Function.update e h1 ((p a).site 44)) h2 ((p b).site 44)) d ≤
      Ψ ((p a).site 44) := fun q a _ =>
    slot_sum_le p (B q) Mb (hBc q) x aB qB (Function.update e h1 ((p a).site 44)) h2 (hB q) d
  have step1 : ∑ q, ∑ a ∈ A q, ∑ b ∈ B q,
      momentAt x (Function.update (Function.update e h1 ((p a).site 44)) h2 ((p b).site 44)) d ≤
      ∑ q, ∑ a ∈ A q, Ψ ((p a).site 44) :=
    sum_le_sum fun q _ => sum_le_sum fun a ha => inner q a ha
  have step2 : ∑ q, ∑ a ∈ A q, Ψ ((p a).site 44) = ∑ a ∈ univ.biUnion A, Ψ ((p a).site 44) :=
    (sum_biUnion hdis).symm
  have per : ∀ s, ∑ a ∈ univ.biUnion A,
      momentAt x (Function.update (Function.update e h1 ((p a).site 44)) h2 s) d ≤
      MU * ∑ s1, fill x aU qU s1 * momentAt x (Function.update (Function.update e h1 s1) h2 s) d := by
    intro s
    have h := slot_sum_le p (univ.biUnion A) MU hUc x aU qU (Function.update e h2 s) h1 hU d
    simp only [Function.update_comm h12]
    exact h
  have e1 : ∑ a ∈ univ.biUnion A, Ψ ((p a).site 44) = Mb * ∑ s, fill x aB qB s *
      ∑ a ∈ univ.biUnion A,
        momentAt x (Function.update (Function.update e h1 ((p a).site 44)) h2 s) d := by
    simp only [hΨ]
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun s _ => by rw [mul_sum]
  have e2 : ∑ s, fill x aB qB s * (MU * ∑ s1, fill x aU qU s1 *
      momentAt x (Function.update (Function.update e h1 s1) h2 s) d) =
      MU * ∑ s1, ∑ s2, fill x aU qU s1 * fill x aB qB s2 *
        momentAt x (Function.update (Function.update e h1 s1) h2 s2) d := by
    simp only [mul_sum]
    conv_lhs => rw [sum_comm]
    exact sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => by ring
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := e1
    _ ≤ Mb * ∑ s, fill x aB qB s * (MU * ∑ s1, fill x aU qU s1 *
          momentAt x (Function.update (Function.update e h1 s1) h2 s) d) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (per s) (hfB s)) hMb
    _ = _ := by rw [e2]; ring

#print axioms pair_sum_le
end
end Short2755.Primary.RootGame.Alias29.Reentry
