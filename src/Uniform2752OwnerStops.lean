import Uniform2752ScreenedLink0
import Uniform2752CarryPath

/-! Statement and proofs; built by the lead before landing.

The stop field of the layer-0 row under `Goodn`, as an EQUALITY.

For a good sample `Goodn (g ω).1`, `lst` has length exactly `a.cap` (`Goodn.len`, `Alias29PortAll.lean:41`) and no
repeats (`Goodn.nodup`, `:45`). With the signer policy (`Policy.signer`, `Uniform2752CarryPath.lean:155`: constant
request `t`, `wide = false`) the scan decision of one answer `x` is
* issue  iff  `gate (layer 4) t screenedRanks x` (`accept_strict`),
* retry  iff  `offer 4 t x ∧ ¬ gate` (`accept_offer`),
* skip   iff  `¬ offer 4 t x`,
and the refusal list `lost (gate ..) (offer 4 t) f L 14` has exactly the same three cases, so
`lost_eq_exhausted`: `lost (gate 0 t screenedRanks) (offer 4 t) pt.2 (lst ..) 14 =
exhausted p.signer.step a.cap 14 s (fun i => pt.2 (L.get i))`.
Proved in two pieces: the per-answer step lemma (`signer_hdec`, from `accept_iff_gate`, which uses `Draw.decode_eq`
and `nx_zero`, `ct_zero`, `kh_eq`, `newNX 0 = NX 0`, `newCT 0 = CT 0`, `hits = KH`), and the list induction over an
abstract tape (`exhausted_eq_lost`, no hypothesis on the tape beyond agreeing with `f` along the list).

`ht : t < 54398` is used only to build a policy with request `t` (`exists_policy`, `newCT 0 = 54398` by `hct`);
the equality itself needs `hreq : ∀ n k s, (p.request n k s).val = t` and nothing else.

Hypotheses: `hcap : a.cap = 722181` (the root cap of the searched tree equals `(data 0).offers`; named, not proved here),
`Goodn` of the sample. Joint satisfiability: `exists_policy` gives a policy for every `t < 54398`; the state type is
free; a good sample exists when `Goodn` is not empty (it has probability at least `1 - loss 0`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
open OracleComp OracleSpec FieldTree FieldTree.Sr FieldTree.Sr.Signer
open scoped Classical

theorem hct : Uniform2752.CountScreen.newCT 0 = 54398 :=
  (((Uniform2752.SignerTables.carryT_eq_newCT (l := 0) (by norm_num)).symm.trans ct_zero.symm).trans
    (rfl : Alt131.CT 0 = 54398))

/-- Per-answer: the decoder accepts `t` with word test `ok` exactly when `gate` does, for `s` the matching ranks. -/
theorem accept_iff_gate (t : ℕ) (ok : (Uniform2752.CountScreen.layer 0).Word → Bool) (s : Finset ℕ)
    (hs : ∀ r, r ∈ s ↔ r < Uniform2752.CountScreen.newNX 0 ∧
      ok (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer 0) r) = true)
    (a : BitVec 256) :
    Uniform2752.CountScreen.Draw.accept 0 t ok a = true ↔ gate (layer 4) t s a = true := by
  have hN : Alt131.NX 0 = Uniform2752.CountScreen.newNX 0 := nx_zero
  have hC : Alt131.CT 0 = Uniform2752.CountScreen.newCT 0 :=
    ct_zero.trans (Uniform2752.SignerTables.carryT_eq_newCT (l := 0) (by norm_num))
  have hK : Alt131.KH = Uniform2753.CountScreen.Rates.hits := by decide
  have hpos : 0 < Uniform2752.CountScreen.newNX 0 := by
    rw [← hN]
    decide
  simp only [gate, allowed, layer_four, hN, hC, hK, decide_eq_true_eq]
  unfold Uniform2752.CountScreen.Draw.accept
  rw [Uniform2752.CountScreen.Draw.decode_eq (by norm_num), Uniform2752.CountScreen.Draw.read_toNat]
  have hm : a.toNat % 2 ^ 144 % Uniform2752.CountScreen.newNX 0 < Uniform2752.CountScreen.newNX 0 :=
    Nat.mod_lt _ hpos
  by_cases hc : a.toNat % 2 ^ 144 < Uniform2752.CountScreen.Draw.cutoff 0
  · rw [if_pos hc]
    have hc' : a.toNat % 2 ^ 144 < Uniform2753.CountScreen.Rates.hits *
        Uniform2752.CountScreen.newCT 0 * Uniform2752.CountScreen.newNX 0 := hc
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, hs]
    tauto
  · rw [if_neg hc]
    have hc' : ¬ a.toNat % 2 ^ 144 < Uniform2753.CountScreen.Rates.hits *
        Uniform2752.CountScreen.newCT 0 * Uniform2752.CountScreen.newNX 0 := hc
    simp only [Option.any_none]
    constructor
    · intro h
      exact absurd h (by simp)
    · rintro ⟨h1, _⟩
      exact absurd h1 hc'

theorem mem_screened (r : ℕ) : r ∈ screenedRanks ↔ r < Uniform2752.CountScreen.newNX 0 ∧
    Uniform2752.CarryPath.strict 0 (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer 0) r) = true := by
  unfold screenedRanks Uniform2752.CarryPath.strict
  simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  first | done | exact Iff.rfl

theorem accept_strict (t : ℕ) (a : BitVec 256) :
    Uniform2752.CountScreen.Draw.accept 0 t (Uniform2752.CarryPath.strict 0) a = true ↔
      gate (layer 4) t screenedRanks a = true :=
  accept_iff_gate t _ _ mem_screened a

theorem accept_offer (t : ℕ) (a : BitVec 256) :
    Uniform2752.CountScreen.Draw.accept 0 t (fun _ => true) a = true ↔ offer 4 t a = true := by
  have hN : Alt131.NX 0 = Uniform2752.CountScreen.newNX 0 := nx_zero
  have h : offer 4 t = gate (layer 4) t (Finset.range (Alt131.NX (layer 4))) := rfl
  rw [h]
  refine accept_iff_gate t (fun _ => true) _ ?_ a
  intro r
  rw [layer_four, hN]
  simp

theorem accept_imp (t : ℕ) (ok : (Uniform2752.CountScreen.layer 0).Word → Bool) (a : BitVec 256)
    (h : Uniform2752.CountScreen.Draw.accept 0 t ok a = true) :
    Uniform2752.CountScreen.Draw.accept 0 t (fun _ => true) a = true := by
  unfold Uniform2752.CountScreen.Draw.accept at h ⊢
  cases hd : Uniform2752.CountScreen.Draw.decode 0 (Uniform2752.CountScreen.Draw.read a) with
  | none => rw [hd] at h; simp at h
  | some v =>
    rw [hd] at h
    simp only [Option.any_some, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, by simp⟩

open Alias29.SignRetry in
theorem step_eq {S : Type} (p : Uniform2752.CarryPath.Policy 0 S) (t : ℕ)
    (hreq : ∀ n k s, (p.request n k s).val = t) (n k : ℕ) (s : S) (x : BitVec 256) :
    p.signer.step n k s x =
      if Uniform2752.CountScreen.Draw.accept 0 t (fun _ => true) x = true then
        (if Uniform2752.CountScreen.Draw.accept 0 t (Uniform2752.CarryPath.strict 0) x = true then
          Decision.issue else Decision.retry (p.signer.next n k s x))
      else Decision.skip (p.signer.next n k s x) := by
  have h := Uniform2752.CarryPath.Policy.step_accept p.signer n k s x
  have hr : (p.request n k s).val = t := hreq n k s
  simp only [Uniform2752.CarryPath.Policy.signer, Uniform2752.CarryPath.rule, hr,
    Bool.false_eq_true, if_false] at h
  exact h

open Alias29.SignRetry in
theorem signer_hdec {S : Type} (p : Uniform2752.CarryPath.Policy 0 S) (t : ℕ)
    (hreq : ∀ n k s, (p.request n k s).val = t) (n k : ℕ) (s : S) (x : BitVec 256) :
    match p.signer.step n k s x with
    | Decision.issue => gate (layer 4) t screenedRanks x = true
    | Decision.retry _ => gate (layer 4) t screenedRanks x = false ∧ offer 4 t x = true
    | Decision.skip _ => gate (layer 4) t screenedRanks x = false ∧ offer 4 t x = false := by
  rw [step_eq p t hreq n k s x]
  have ao := accept_offer t x
  have as := accept_strict t x
  have imp := accept_imp t (Uniform2752.CarryPath.strict 0) x
  by_cases ho : Uniform2752.CountScreen.Draw.accept 0 t (fun _ => true) x = true
  · by_cases hs : Uniform2752.CountScreen.Draw.accept 0 t (Uniform2752.CarryPath.strict 0) x = true
    · rw [if_pos ho, if_pos hs]
      exact as.1 hs
    · rw [if_pos ho, if_neg hs]
      refine ⟨?_, ao.1 ho⟩
      have : ¬ gate (layer 4) t screenedRanks x = true := fun h => hs (as.2 h)
      simpa using this
  · rw [if_neg ho]
    have h1 : ¬ offer 4 t x = true := fun h => ho (ao.2 h)
    have h2 : ¬ gate (layer 4) t screenedRanks x = true := fun h => ho (imp (as.2 h))
    exact ⟨by simpa using h2, by simpa using h1⟩

/-- The list induction over an abstract tape. -/
theorem exhausted_eq_lost {S ι : Type} [Fintype ι] [DecidableEq ι]
    (v : Alias29.SignRetry.Visit S (BitVec 256)) (G A : BitVec 256 → Bool) (f : ι → BitVec 256)
    (hdec : ∀ n k s x, match v n k s x with
      | Alias29.SignRetry.Decision.issue => G x = true
      | Alias29.SignRetry.Decision.retry _ => G x = false ∧ A x = true
      | Alias29.SignRetry.Decision.skip _ => G x = false ∧ A x = false) :
    ∀ (n : ℕ) (L : List ι) (hL : L.length = n) (tape : Fin n → BitVec 256)
      (htape : ∀ i : Fin n, tape i = f (L.get (i.cast hL.symm))) (k : ℕ) (s : S),
      Alias29.SignRetry.exhausted v n k s tape = lost G A f L k := by
  intro n
  induction n with
  | zero =>
    intro L hL tape htape k s
    cases L with
    | nil => rfl
    | cons a as => simp at hL
  | succ n ih =>
    intro L hL tape htape k s
    cases L with
    | nil => simp at hL
    | cons a as =>
      have hL' : as.length = n := by simpa using hL
      cases k with
      | zero => rfl
      | succ k =>
        have h0 : tape 0 = f a := htape 0
        have h := hdec n k s (tape 0)
        have ih' := fun k' s' => ih as hL' (fun i => tape i.succ) (fun i => htape i.succ) k' s'
        rw [h0] at h
        simp only [Alias29.SignRetry.exhausted, lost, h0]
        cases hv : v n k s (f a) with
        | issue =>
          rw [hv] at h
          simp [h]
        | skip u =>
          rw [hv] at h
          rw [if_neg (by simp [h.1]), if_neg (by simp [h.2])]
          exact ih' (k+1) u
        | retry u =>
          rw [hv] at h
          rw [if_neg (by simp [h.1]), if_pos h.2]
          exact ih' k u

/-- Under `Goodn`, the refusal event of `failSpace` is the scan's exhaustion, as an equality. -/
theorem lost_eq_exhausted {S : Type} {a : Shp} (hcap : a.cap = 722181)
    (pt : Space a) (hg : Goodn Alias29.Shortage.merkleNodeOf rsd a pt.1)
    (p : Uniform2752.CarryPath.Policy 0 S) (t : ℕ) (hreq : ∀ n k s, (p.request n k s).val = t) (s : S) :
    lost (gate (layer 4) t screenedRanks) (offer 4 t) pt.2
        (lst Alias29.Shortage.merkleNodeOf rsd a pt.1) 14 =
      Alias29.SignRetry.exhausted p.signer.step 722181 14 s
        (fun i => pt.2 ((lst Alias29.Shortage.merkleNodeOf rsd a pt.1).get
          (i.cast (hcap ▸ Goodn.len Alias29.Shortage.merkleNodeOf rsd hg).symm))) := by
  have hL : (lst Alias29.Shortage.merkleNodeOf rsd a pt.1).length = 722181 :=
    hcap ▸ Goodn.len Alias29.Shortage.merkleNodeOf rsd hg
  exact (exhausted_eq_lost p.signer.step (gate (layer 4) t screenedRanks) (offer 4 t) pt.2
    (signer_hdec p t hreq) 722181 _ hL _ (fun _ => rfl) 14 s).symm

/-- A policy with request `t` exists for every `t < 54398`. -/
theorem exists_policy {t : ℕ} (ht : t < 54398) :
    ∃ p : Uniform2752.CarryPath.Policy 0 Unit, ∀ n k s, (p.request n k s).val = t :=
  ⟨{ request := fun _ _ _ => ⟨t, by rw [hct]; exact ht⟩
     wide := fun _ _ _ => false
     next := fun _ _ s _ => s }, fun _ _ _ => rfl⟩

#print axioms accept_iff_gate
#print axioms signer_hdec
#print axioms exhausted_eq_lost
#print axioms lost_eq_exhausted
#print axioms exists_policy
end
end Alias29.Shortage.Keys.Family
