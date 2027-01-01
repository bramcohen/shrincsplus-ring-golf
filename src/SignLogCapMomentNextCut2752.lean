import SignLogCapMomentTrace2752

/-! # The next cut after a quiet stretch (CERT.3.2.7: `hpass`, `hfail` of `tail_chain`)

See docs/reduction/SignLogCapMomentChain2752.md, section "Next cut". Over the abstract run of
`Cuts`: after cut `i` at time `n` and count `j`, a stretch `(n, t]` is quiet when no unfinished
state before `L` in it is ready for cut `i+1` (at `j` or `j+1`).

* `next_after`: after a quiet `(n, t]`, cut `i+1` (if any) is after `t`.
* `next_at`: if `(n, t)` is quiet and `t` is ready, cut `i+1` is at `t`.
* `fee_ge`: after a quiet `(n, t]` with `t ≤ L`, the blocks at `t` are at most the fee of `i+1`.
* `fee_at`: at a first ready `t` with cut `i+1` live, the fee is the blocks at `t`.
* `fee_le_late`, `fee_le_exit`: at `t ≥ L`, or after the run stops at `t`, the fee is at most the
  blocks at `t`.
-/

namespace Alias29.U2752.LogCap.Price
namespace Cuts
noncomputable section
set_option autoImplicit false
open Classical

variable {M : Type} {ready : ℕ → ℕ → M → Prop} {U : ℕ → Prop} {S : ℕ → M} {L : ℕ}

/-- No ready state for cut `i+1` at count `j` or `j+1` at unfinished times in `(n, t]` before `L`. -/
def Quiet (ready : ℕ → ℕ → M → Prop) (U : ℕ → Prop) (S : ℕ → M) (L i j n t : ℕ) : Prop :=
  ∀ m, n < m → m ≤ t → m < L → U m → ¬ (ready (i + 1) j (S m) ∨ ready (i + 1) (j + 1) (S m))

theorem next_after {i n j t : ℕ} (h : cutAt ready U S L i = some (n, j))
    (q : Quiet ready U S L i j n t) {m k : ℕ} (h' : cutAt ready U S L (i + 1) = some (m, k)) :
    t < m := by
  unfold cutAt at h'
  rw [h] at h'
  simp only at h'
  split at h'
  · rename_i e
    cases h'
    obtain ⟨hnm, hmL, hU, hr⟩ := Nat.find_spec e
    by_contra hle
    exact q _ hnm (Nat.le_of_not_lt hle) hmL hU hr
  · cases h'

theorem next_at {i n j t : ℕ} (h : cutAt ready U S L i = some (n, j)) (hnt : n < t) (htL : t < L)
    (hUt : U t) (hr : ready (i + 1) j (S t) ∨ ready (i + 1) (j + 1) (S t))
    (q : ∀ m, n < m → m < t → m < L → U m → ¬ (ready (i + 1) j (S m) ∨ ready (i + 1) (j + 1) (S m))) :
    ∃ k, cutAt ready U S L (i + 1) = some (t, k) := by
  have ex : ∃ m, n < m ∧ m < L ∧ U m ∧ (ready (i + 1) j (S m) ∨ ready (i + 1) (j + 1) (S m)) :=
    ⟨t, hnt, htL, hUt, hr⟩
  have hfind : Nat.find ex = t := by
    refine le_antisymm (Nat.find_min' ex ⟨hnt, htL, hUt, hr⟩) ?_
    by_contra hlt
    obtain ⟨a, b, c, d⟩ := Nat.find_spec ex
    exact q _ a (Nat.lt_of_not_le hlt) b c d
  unfold cutAt
  rw [h]
  simp only
  rw [dif_pos ex]
  exact ⟨_, by rw [hfind]⟩

theorem fee_ge {comp : ℕ → ℕ} (mono : Monotone comp) {i n j t : ℕ}
    (h : cutAt ready U S L i = some (n, j)) (q : Quiet ready U S L i j n t) (htL : t ≤ L) :
    comp t ≤ cut ready U S L comp (i + 1) := by
  unfold cut
  split
  · exact mono htL
  · rename_i hs
    obtain ⟨j', hj⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨m, e, ht, _⟩ := status_some hj
    rw [ht]
    exact mono (next_after h q e).le

theorem fee_at {comp : ℕ → ℕ} {i n j t : ℕ} (h : cutAt ready U S L i = some (n, j)) (hnt : n < t)
    (htL : t < L) (hUt : U t) (hr : ready (i + 1) j (S t) ∨ ready (i + 1) (j + 1) (S t))
    (q : ∀ m, n < m → m < t → m < L → U m → ¬ (ready (i + 1) j (S m) ∨ ready (i + 1) (j + 1) (S m)))
    (hlive : status ready U S L (i + 1) ≠ none) :
    cut ready U S L comp (i + 1) = comp t := by
  obtain ⟨k, e⟩ := next_at h hnt htL hUt hr q
  unfold cut time
  rw [if_neg hlive, e]
  rfl

theorem fee_le_late {comp : ℕ → ℕ} (mono : Monotone comp) {i t : ℕ} (hLt : L ≤ t) :
    cut ready U S L comp (i + 1) ≤ comp t := by
  unfold cut
  split
  · exact mono hLt
  · rename_i hs
    obtain ⟨j', hj⟩ := Option.ne_none_iff_exists'.mp hs
    exact mono ((cut_ready hj).1.le.trans hLt)

theorem fee_le_exit {comp : ℕ → ℕ} (mono : Monotone comp) (hdown : ∀ a b, a ≤ b → U b → U a)
    {i n j t : ℕ} (hstable : ∀ m, t ≤ m → comp m = comp t)
    (h : cutAt ready U S L i = some (n, j)) (q : Quiet ready U S L i j n t) (hU : ¬ U t)
    (htL : t ≤ L) : cut ready U S L comp (i + 1) ≤ comp t := by
  unfold cut
  split
  · exact (hstable L htL).le
  · rename_i hs
    obtain ⟨j', hj⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨m, e, ht, _⟩ := status_some hj
    have hm := next_after h q e
    have hUm := (cutAt_spec e).2.1
    exact absurd (hdown t m hm.le hUm) hU

#print axioms next_after
#print axioms next_at
#print axioms fee_ge
#print axioms fee_at
#print axioms fee_le_late
#print axioms fee_le_exit

end
end Cuts
end Alias29.U2752.LogCap.Price
