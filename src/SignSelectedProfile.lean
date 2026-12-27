import SignPathCursor
import VerifierDescriptors2752

/-! Statement and proofs; built by the lead before landing.

A place selected by the digest comes from an accepted digest. The signer's profile of that place is
the verifier's descriptor index of the digest, since both are the same two threshold tests on the
column and the row of the place of the layout. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open Uniform2752
open Uniform2752.Digest (Mark Place Accepted)
set_option autoImplicit false

theorem select_good {mark : Mark} {fs : Uniform2752.Loop.History Place} {a : BitVec 256} {p : Place}
    (h : Uniform2752.Digest.select mark fs a = some p) :
    ∃ g : Uniform2752.Digest.good a, p = (Uniform2752.Digest.layout ⟨a,g⟩).1.1 := by
  have h1 := ((Uniform2752.Digest.select_iff mark fs a p).1 h).1
  unfold Uniform2752.Digest.pick at h1
  by_cases g : Uniform2752.Digest.good a
  · rw [dif_pos g] at h1
    by_cases hm : (Uniform2752.Digest.layout ⟨a,g⟩).2 = mark (Uniform2752.Digest.layout ⟨a,g⟩).1
    · rw [if_pos hm] at h1
      exact ⟨g,(Option.some.inj h1).symm⟩
    · rw [if_neg hm] at h1
      exact absurd h1 (by simp)
  · rw [dif_neg g] at h1
    exact absurd h1 (by simp)

theorem profile_select {mark : Mark} {fs : Uniform2752.Loop.History Place} {a : BitVec 256} {p : Place}
    (h : Uniform2752.Digest.select mark fs a = some p) :
    ∃ g : Uniform2752.Digest.good a, profile p = Verifier.Descriptors.profileIndex ⟨a,g⟩ := by
  obtain ⟨g,e⟩ := select_good h
  refine ⟨g, Fin.ext ?_⟩
  subst e
  rfl

#print axioms select_good
#print axioms profile_select
end Alias29.U2752.Signer.Scan.PathWire
