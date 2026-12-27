import SignTopTokens
import Uniform2752DigestRates

/-! Statement and proofs; built by the lead before landing.

A place selected by the digest with the token marks of the two top children comes from an accepted
digest whose token is the token of the oppositeChild child of the place. With the value of field 139
equal to the quotient of that child, the token and the field are the two split values of the same
child, in the form the verifier's last step consumes. -/
namespace Alias29.U2752.Signer.TopTokens
open Alias29.Images.FieldTree (Node)
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false

/-- The oppositeChild child of the top pair, as indexed by the HT3 leaf of the place. -/
def oppositeChild (P : Node × Node) (p : Place) : Node := if p.2.2.2.val < 256 then P.2 else P.1

theorem select_token {P : Node × Node} {fs : Uniform2752.Loop.History Place} {a : BitVec 256}
    {p : Place} (h : Uniform2752.Digest.select (mark P) fs a = some p) :
    ∃ g : Uniform2752.Digest.good a, p = (Uniform2752.Digest.layout ⟨a,g⟩).1.1 ∧
      (Uniform2752.Digest.layout ⟨a,g⟩).2.val = Top.token (oppositeChild P p) := by
  have h1 := ((Uniform2752.Digest.select_iff (mark P) fs a p).1 h).1
  unfold Uniform2752.Digest.pick at h1
  by_cases g : Uniform2752.Digest.good a
  · rw [dif_pos g] at h1
    by_cases hm : (Uniform2752.Digest.layout ⟨a,g⟩).2 = mark P (Uniform2752.Digest.layout ⟨a,g⟩).1
    · rw [if_pos hm] at h1
      have e : p = (Uniform2752.Digest.layout ⟨a,g⟩).1.1 := (Option.some.inj h1).symm
      subst e
      exact ⟨g,rfl,congrArg Fin.val hm⟩
    · rw [if_neg hm] at h1
      exact absurd h1 (by simp)
  · rw [dif_neg g] at h1
    exact absurd h1 (by simp)

theorem token_quotient {P : Node × Node} {fs : Uniform2752.Loop.History Place} {a : BitVec 256}
    {p : Place} (h : Uniform2752.Digest.select (mark P) fs a = some p) {f : Nat}
    (hf : f = Top.quotient (oppositeChild P p)) :
    ∃ g : Uniform2752.Digest.good a, p = (Uniform2752.Digest.layout ⟨a,g⟩).1.1 ∧
      (Uniform2752.Digest.layout ⟨a,g⟩).2.val = (oppositeChild P p).toNat / 2^19 / 5 % 75723 ∧
      f = (oppositeChild P p).toNat / 2^19 / (5 * 75723) := by
  obtain ⟨g,e,t⟩ := select_token h
  exact ⟨g,e,t,hf⟩

#print axioms select_token
#print axioms token_quotient
end Alias29.U2752.Signer.TopTokens
