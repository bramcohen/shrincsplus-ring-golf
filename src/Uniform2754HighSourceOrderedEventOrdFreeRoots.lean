import Uniform2754HighSourceOrderedEventOrdFreeDefs
/-!
Free runs and roots (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`AntiOff p p'` : `p'` is at site offset 512, 1537 or 1536 from `p` (mod 2049).
`free_run_parent_offsets` : a free run (`1 <= l`) has two parents `p, p'` in `roots s ∪ Q s` with `AntiOff p p'`, never in one common run of length `<= 511`.
`antiOff_three_sites` : for each `p` at most three sites `p'` satisfy `AntiOff p p'`.
Consequence for the cluster count: a free run whose one parent is the root `r` of date `s` has its other parent in a fixed set of at most three sites determined by `r`
(and `roots s` has at most one site), so the free runs that use a root are not covered by the claim "two distinct runs of `Q_s`": they need only ONE pin, at a prescribed site.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def AntiOff (p p' : Site) : Prop :=
  p'.val = (p.val + 512) % 2049 ∨ p'.val = (p.val + 1537) % 2049 ∨ p'.val = (p.val + 1536) % 2049

theorem free_run_parent_offsets {Q roots : ℕ → Finset Site} {s : ℕ} {x : Site} {l : ℕ}
    (hl : 1 ≤ l) (h : FreeRunAt Q roots s x l) :
    ∃ p ∈ roots s ∪ Q s, ∃ p' ∈ roots s ∪ Q s, AntiOff p p' ∧
      ∀ (y : Site) (m : ℕ), m ≤ 511 →
        ¬ (p ∈ avIvl y m ∪ avIvl (sh y) m ∧ p' ∈ avIvl y m ∪ avIvl (sh y) m) := by
  obtain ⟨p, hp, p', hp', b, b', hb, hb', hno⟩ := free_run_parents_two_runs hl h
  refine ⟨p, hp, p', hp', ?_, hno⟩
  have hstep : step p' b' = sh (step p b) := by rw [hb, hb']
  rcases antipodal_parent_offsets p p' b b' hstep with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem antiOff_three_sites (p : Site) :
    ∃ S : Finset Site, S.card ≤ 3 ∧ ∀ p', AntiOff p p' → p' ∈ S := by
  refine ⟨{⟨(p.val + 512) % 2049, Nat.mod_lt _ (by norm_num)⟩,
      ⟨(p.val + 1537) % 2049, Nat.mod_lt _ (by norm_num)⟩,
      ⟨(p.val + 1536) % 2049, Nat.mod_lt _ (by norm_num)⟩}, Finset.card_le_three, ?_⟩
  intro p' h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

#print axioms free_run_parent_offsets
#print axioms antiOff_three_sites
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
