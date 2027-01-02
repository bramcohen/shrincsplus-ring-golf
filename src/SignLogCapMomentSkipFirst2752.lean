import SignLogCapMomentSkipClock2752

/-! SkipFirstReturn2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan (TFixed atHash reply)

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

namespace Cuts

theorem skip_next {M : Type} {R : ℕ → ℕ → M → Prop} {U : ℕ → Prop}
    {S : ℕ → M} {L n i u : ℕ} {j : Level} (b : ℕ → ℕ)
    (mono : Monotone b) (down : ∀ a c, a ≤ c → U c → U a)
    (stable : ¬ U u → u ≤ L → b L = b u)
    (cut0 : cutAt R U S L i = some (n,j.val)) (later : n < u)
    (last : (U u ∧ R (i+1) j.val (S u)) ∨ ¬ U u)
    (guard : R (i+1) j.val (S u) → i+1 + 2^21 * j.val < 2^25)
    (quiet : ∀ r, n < r → r < u → U r → ∀ k, ¬ R (i+1) k (S r)) :
    cut R U S L b (i+1) ≤ b u ∧
      (status R U S L (i+1) = none ∨ status R U S L (i+1) = some j) := by
  by_cases endLive : u < L ∧ U u
  · obtain ⟨small,hu⟩ := endLive
    have ready := (last.resolve_right (not_not.mpr hu)).2
    have ex : ∃ r, n < r ∧ r < L ∧ U r ∧
        (R (i+1) j.val (S r) ∨ R (i+1) (j.val+1) (S r)) :=
      ⟨u,later,small,hu,.inl ready⟩
    have hit : Nat.find ex = u := by
      refine le_antisymm (Nat.find_min' ex ⟨later,small,hu,.inl ready⟩) ?_
      by_contra h
      obtain ⟨nr,_,hr,rr⟩ := Nat.find_spec ex
      exact rr.elim (quiet _ nr (Nat.lt_of_not_le h) hr _) (quiet _ nr (Nat.lt_of_not_le h) hr _)
    have eq : cutAt R U S L (i+1) = some (u,j.val) := by
      rw [cutAt,cut0]
      simp only
      rw [dif_pos ex,hit,if_pos ready]
    have active : j.val < 15 ∧ i+1 + 2^21 * j.val < 2^25 := by
      exact ⟨j.isLt,guard ready⟩
    have st : status R U S L (i+1) = some j := by
      rw [status,eq]
      simp only
      rw [dif_pos active]
    refine ⟨?_,.inr st⟩
    simp [cut,st,time,eq]
  · have no : ¬ ∃ r, n < r ∧ r < L ∧ U r ∧
        (R (i+1) j.val (S r) ∨ R (i+1) (j.val+1) (S r)) := by
      rintro ⟨r,nr,small,hr,rr⟩
      have ru : r < u := by
        by_contra h
        exact endLive ⟨lt_of_le_of_lt (Nat.le_of_not_gt h) small,down _ _ (Nat.le_of_not_gt h) hr⟩
      exact rr.elim (quiet r nr ru hr _) (quiet r nr ru hr _)
    have eq : cutAt R U S L (i+1) = none := by
      rw [cutAt,cut0]
      simp only
      rw [dif_neg no]
    have st : status R U S L (i+1) = none := by simp [status,eq]
    refine ⟨?_,.inl st⟩
    rw [cut,if_pos st]
    by_cases h : u < L
    · exact (stable (fun hu => endLive ⟨h,hu⟩) h.le).le
    · exact mono (Nat.le_of_not_gt h)

#print axioms skip_next
end Cuts

end
end Alias29.U2752.LogCap.Price
