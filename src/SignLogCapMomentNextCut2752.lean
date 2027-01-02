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

/-- A ready candidate bounds the time of the next cut. -/
theorem next_le {i n j t m k : ℕ} (h : cutAt ready U S L i = some (n, j))
    (h' : cutAt ready U S L (i + 1) = some (m, k))
    (after : n < t) (room : t < L) (openAt : U t)
    (atReady : ready (i + 1) j (S t) ∨ ready (i + 1) (j + 1) (S t)) : m ≤ t := by
  have ex : ∃ r, n < r ∧ r < L ∧ U r ∧
      (ready (i + 1) j (S r) ∨ ready (i + 1) (j + 1) (S r)) := ⟨t, after, room, openAt, atReady⟩
  unfold cutAt at h'
  rw [h] at h'
  simp only at h'
  rw [dif_pos ex] at h'
  have time : Nat.find ex = m := congrArg Prod.fst (Option.some.inj h')
  rw [← time]
  exact Nat.find_min' ex ⟨after, room, openAt, atReady⟩

theorem next_count {i n j m k : ℕ} (h : cutAt ready U S L i = some (n, j))
    (h' : cutAt ready U S L (i + 1) = some (m, k)) : k = j ∨ k = j + 1 := by
  unfold cutAt at h'
  rw [h] at h'
  simp only at h'
  split at h'
  · rename_i ex
    have count : (if ready (i + 1) j (S (Nat.find ex)) then j else j + 1) = k :=
      congrArg Prod.snd (Option.some.inj h')
    split at count
    · exact Or.inl count.symm
    · exact Or.inr count.symm
  · cases h'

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

/-! ### Agreement of the cuts -/

theorem find_agree {P P' : ℕ → Prop} {iP : DecidablePred P} (h : ∃ m, P m) {T : ℕ}
    (hT : @Nat.find P iP h ≤ T) (agree : ∀ m, m ≤ T → (P m ↔ P' m)) :
    ∃ h' : (∃ m, P' m), ∀ iP' : DecidablePred P', @Nat.find P' iP' h' = @Nat.find P iP h := by
  have h' : ∃ m, P' m := ⟨Nat.find h, (agree _ hT).mp (Nat.find_spec h)⟩
  refine ⟨h', fun iP' => le_antisymm (Nat.find_min' h' ((agree _ hT).mp (Nat.find_spec h))) ?_⟩
  by_contra hlt
  have hl := Nat.lt_of_not_le hlt
  exact Nat.find_min h hl ((agree _ (hl.le.trans hT)).mpr (Nat.find_spec h'))

theorem cutAt_pred {i n j : ℕ} (h : cutAt ready U S L (i + 1) = some (n, j)) :
    ∃ n0 j0, cutAt ready U S L i = some (n0, j0) ∧ n0 < n := by
  cases hi : cutAt ready U S L i with
  | none =>
    unfold cutAt at h
    rw [hi] at h
    cases h
  | some p =>
    obtain ⟨n0, j0⟩ := p
    exact ⟨n0, j0, rfl, cutAt_succ hi h⟩

theorem cutAt_le {i n j : ℕ} (h : cutAt ready U S L i = some (n, j)) :
    ∀ k, k ≤ i → ∃ nk jk, cutAt ready U S L k = some (nk, jk) ∧ nk ≤ n := by
  induction i generalizing n j with
  | zero =>
    intro k hk
    rw [Nat.le_zero.mp hk]
    exact ⟨n, j, h, le_rfl⟩
  | succ i ih =>
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · obtain ⟨n0, j0, h0, hn0⟩ := cutAt_pred h
      obtain ⟨nk, jk, e, hnk⟩ := ih h0 k (Nat.le_of_lt_succ hk)
      exact ⟨nk, jk, e, hnk.trans hn0.le⟩
    · exact ⟨n, j, h, le_rfl⟩

variable {ready' : ℕ → ℕ → M → Prop} {U' : ℕ → Prop} {S' : ℕ → M}

/-- Runs that agree up to `T` have the same cuts up to `T`. -/
theorem cutAt_agree {T : ℕ} (hU : ∀ m, m ≤ T → (U m ↔ U' m))
    (hr : ∀ m, m ≤ T → ∀ a b, (ready a b (S m) ↔ ready' a b (S' m))) :
    ∀ i n j, cutAt ready U S L i = some (n, j) → n ≤ T → cutAt ready' U' S' L i = some (n, j) := by
  intro i
  induction i with
  | zero =>
    intro n j h hn
    unfold cutAt at h ⊢
    split at h
    · rename_i hex
      cases h
      obtain ⟨hex', e⟩ := find_agree hex hn fun m hm =>
        and_congr Iff.rfl (and_congr (hU m hm) (hr m hm 0 0))
      rw [dif_pos hex', e _]
    · cases h
  | succ i ih =>
    intro n j h hn
    obtain ⟨n0, j0, h0, hn0⟩ := cutAt_pred h
    have h0' := ih n0 j0 h0 (hn0.le.trans hn)
    unfold cutAt at h ⊢
    rw [h0] at h
    rw [h0']
    simp only at h ⊢
    split at h
    · rename_i hex
      cases h
      obtain ⟨hex', e⟩ := find_agree hex hn fun m hm =>
        and_congr Iff.rfl (and_congr Iff.rfl (and_congr (hU m hm)
          (or_congr (hr m hm (i + 1) j0) (hr m hm (i + 1) (j0 + 1)))))
      rw [dif_pos hex', e _]
      by_cases hj : ready (i + 1) j0 (S (Nat.find hex))
      · rw [if_pos hj, if_pos ((hr _ hn (i + 1) j0).mp hj)]
      · rw [if_neg hj, if_neg fun h' => hj ((hr _ hn (i + 1) j0).mpr h')]
    · cases h

theorem status_agree {T : ℕ} (hU : ∀ m, m ≤ T → (U m ↔ U' m))
    (hr : ∀ m, m ≤ T → ∀ a b, (ready a b (S m) ↔ ready' a b (S' m))) {i n j : ℕ}
    (h : cutAt ready U S L i = some (n, j)) (hn : n ≤ T) :
    ∀ k, k ≤ i → status ready U S L k = status ready' U' S' L k := by
  intro k hk
  obtain ⟨nk, jk, e, hnk⟩ := cutAt_le h k hk
  have e' := cutAt_agree hU hr k nk jk e (hnk.trans hn)
  unfold status
  rw [e, e']

/-- Time of cut `i`, or the fuel `L` when the run does not reach it. -/
def timeL (ready : ℕ → ℕ → M → Prop) (U : ℕ → Prop) (S : ℕ → M) (L i : ℕ) : ℕ :=
  match cutAt ready U S L i with
  | none => L
  | some p => p.1

/-- Every cut up to `i` is at or before `timeL i`. -/
theorem timeL_bound {i : ℕ} : ∀ k, k ≤ i → ∀ n j, cutAt ready U S L k = some (n, j) →
    n ≤ timeL ready U S L i := by
  intro k hk n j e
  unfold timeL
  cases h : cutAt ready U S L i with
  | none => exact (cutAt_spec e).1.le
  | some p =>
    obtain ⟨n0, j0⟩ := p
    obtain ⟨nk, jk, e', hle⟩ := cutAt_le h k hk
    rw [e] at e'
    cases e'
    exact hle

/-- Runs that agree up to `timeL i` of the first have the same cuts `0..i`. -/
theorem cutAt_eq_upto {i T : ℕ} (hT : timeL ready U S L i ≤ T)
    (hU : ∀ m, m ≤ T → (U m ↔ U' m))
    (hr : ∀ m, m ≤ T → ∀ a b, (ready a b (S m) ↔ ready' a b (S' m))) :
    ∀ k, k ≤ i → cutAt ready U S L k = cutAt ready' U' S' L k := by
  intro k hk
  cases e1 : cutAt ready U S L k with
  | some p =>
    obtain ⟨n, j⟩ := p
    exact (cutAt_agree hU hr k n j e1 ((timeL_bound k hk n j e1).trans hT)).symm
  | none =>
    cases e2 : cutAt ready' U' S' L k with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨n, j⟩ := p
      cases ei : cutAt ready U S L i with
      | some q =>
        obtain ⟨n0, j0⟩ := q
        obtain ⟨nk, jk, e', _⟩ := cutAt_le ei k hk
        rw [e1] at e'
        cases e'
      | none =>
        have hL : L ≤ T := by
          unfold timeL at hT
          rw [ei] at hT
          exact hT
        have back := cutAt_agree (ready := ready') (U := U') (S := S') (ready' := ready) (U' := U)
          (S' := S) (fun m hm => (hU m hm).symm) (fun m hm a b => (hr m hm a b).symm) k n j e2
          ((cutAt_spec e2).1.le.trans hL)
        rw [e1] at back
        cases back

#print axioms next_after
#print axioms next_at
#print axioms next_le
#print axioms next_count
#print axioms fee_ge
#print axioms fee_at
#print axioms fee_le_late
#print axioms fee_le_exit
#print axioms cutAt_agree
#print axioms status_agree
#print axioms timeL_bound
#print axioms cutAt_eq_upto

end
end Cuts
end Alias29.U2752.LogCap.Price
