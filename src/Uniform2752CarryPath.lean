import Uniform2752DrawCount
import Uniform2752SearchStage

/-! A layer may choose the next carry and screen from its current state.
The state can remember every previous 256-bit answer. Choosing a valid
carry before the next draw gives the same strict exhaustion probability
for every choice. Widening the screen can only reduce it. -/

namespace Uniform2752.CarryPath
open Alias29.SignRetry Finset Uniform2752.CountScreen Uniform2752.OfferScan
open Uniform2753.CountScreen.Rates (loss bits)
set_option autoImplicit false

variable {i c d : ℕ} {S : Type}

def low (x : BitVec 256) := x.toNat % 2^144

theorem uniform_low : Uniform low (2^144) (2^112) where
  positive := by decide
  fits x := Nat.mod_lt _ (by decide)
  count s sub := by
    have h := Draw.lift_card sub (f := fun a => decide (low a ∈ s)) (by
      intro x
      rw [decide_eq_true_eq]
      rfl)
    rw [← h]
    apply congrArg Finset.card
    ext x
    simp [takeSet]

def strict (i : ℕ) (w : (layer i).Word) := decide ((layer i).Screened w)

def offered (i c : ℕ) : Finset (BitVec 256) :=
  univ.filter (fun x => Draw.accept i c (fun _ => true) x)

def selected (i c : ℕ) : Finset (BitVec 256) :=
  univ.filter (fun x => Draw.accept i c (strict i) x)

private theorem selected_sub (i c : ℕ) : selected i c ⊆ offered i c := by
  intro x hx
  have a := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold Draw.accept at a ⊢
  cases h : Draw.decode i (Draw.read x) <;> simp [h] at a ⊢
  exact a.1

noncomputable def baseline (i c n k : ℕ) := failure (visit (offered i c) (selected i c)) n k ()

/-- Exact carry symmetry includes the cutoff, the screen and both limits. -/
theorem same (hi : i < 4) (hc : c < newCT i) (hd : d < newCT i) (n k : ℕ) :
    baseline i c n k = baseline i d n k := by
  have full : (offered i c).card = (offered i d).card := by
    exact (Draw.accept_card hi hc _).trans (Draw.accept_card hi hd _).symm
  have ok : (selected i c).card = (selected i d).card :=
    (Draw.screened_card hi hc).trans (Draw.screened_card hi hd).symm
  unfold baseline
  induction n generalizing k with
  | zero => rw [zero_attempts, zero_attempts]
  | succ n ih =>
    cases k with
    | zero => rw [zero_slots, zero_slots]
    | succ k =>
      rw [recurrence (selected_sub i c), recurrence (selected_sub i d),
        miss, miss, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
        card_sdiff_of_subset (selected_sub i c), card_sdiff_of_subset (selected_sub i d),
        full, ok, ih (k+1), ih k]

theorem strict_bound (hi : i < 4) (hc : c < newCT i) :
    loss i + baseline i c (data i).offers 14 ≤
      ((data i).share / 10000 : ℚ) / 2 ^ bits i := by
  have hm : offered i c = matching low i c := by
    ext x
    rw [offered, matching, takeSet, mem_filter, mem_filter, Draw.offer_iff hi]
    rfl
  have hs : selected i c = screened low i c := by
    ext x
    rw [selected, screened, takeSet, mem_filter, mem_filter]
    unfold strict
    rw [Draw.selected_iff hi]
    rfl
  rw [baseline, hm, hs]
  exact (stage_bound uniform_low hi hc (Subset.refl _)).trans (CountScreen.strict_bound hi)

/-- Both counters are passed after subtracting one. Only the state update
sees the new answer. In particular the carry cannot depend on that answer. -/
structure Policy (i : ℕ) (S : Type) where
  request : ℕ → ℕ → S → Fin (newCT i)
  wide : ℕ → ℕ → S → Bool
  next : ℕ → ℕ → S → BitVec 256 → S

def rule (i : ℕ) (wide : Bool) := if wide then Draw.covering (layer i) else strict i

/-- Decode the answer once. An unmatched carry or a cutoff rejection
spends just one offer. A failed screen also spends a rejection slot. -/
def Policy.step (p : Policy i S) : Visit S (BitVec 256) := fun n k s x =>
  match Draw.decode i (Draw.read x) with
  | none => .skip (p.next n k s x)
  | some v =>
    if v.carry = (p.request n k s).val then
      if rule i (p.wide n k s) v.word then .issue else .retry (p.next n k s x)
    else .skip (p.next n k s x)

theorem Policy.step_accept (p : Policy i S) (n k : ℕ) (s : S) (x : BitVec 256) :
    let c := (p.request n k s).val
    p.step n k s x = if Draw.accept i c (fun _ => true) x then
      if Draw.accept i c (rule i (p.wide n k s)) x then .issue else .retry (p.next n k s x)
    else .skip (p.next n k s x) := by
  unfold step Draw.accept
  cases Draw.decode i (Draw.read x) with
  | none => simp
  | some v =>
    by_cases m : v.carry = (p.request n k s).val <;> simp [m]

local instance (r : Uniform2753.CountScreen.Row) (w : r.Word) : Decidable (r.Covers w) := by
  unfold Uniform2753.CountScreen.Row.Covers
  infer_instance

private theorem passes {x : BitVec 256} (h : Draw.accept i c (strict i) x = true)
    (wide : Bool) : Draw.accept i c (rule i wide) x = true := by
  cases wide with
  | false => exact h
  | true =>
    unfold Draw.accept at h ⊢
    cases e : Draw.decode i (Draw.read x) <;> simp [e, rule, strict] at h ⊢
    exact ⟨h.1, by rw [Draw.covering, decide_eq_true_eq]; exact h.2.2.1⟩

private def erase : Decision S → Decision Unit
  | .issue => .issue
  | .skip _ => .skip ()
  | .retry _ => .retry ()

/-- Replace one visit at a time. State updates are unrestricted since
the induction hypothesis gives the same answer at every successor. -/
private theorem history_eq {X C : Type} [Fintype X] [Nonempty X]
    (f : Visit S X) (g : C → Visit Unit X) (ask : ℕ → ℕ → S → C)
    (law : ∀ a b n k, failure (g a) n k () = failure (g b) n k ())
    (agree : ∀ n k s x, erase (f n k s x) = g (ask n k s) n k () x)
    (n k : ℕ) (s : S) (c : C) : failure f n k s = failure (g c) n k () := by
  induction n generalizing k s c with
  | zero => rw [zero_attempts, zero_attempts]
  | succ n ih =>
    cases k with
    | zero => rw [zero_slots, zero_slots]
    | succ k =>
      rw [law c (ask n k s), split_head, split_head]
      apply expect_congr rfl
      intro x _
      rw [← agree]
      cases f n k s x with
      | issue => rfl
      | skip t => exact ih (k+1) t _
      | retry t => exact ih k t _

/-- The signer uses the strict screen on every draw. -/
def Policy.signer (p : Policy i S) := { p with wide := fun _ _ _ => false }

private theorem agree (p : Policy i S) (n k : ℕ) (s : S) (x : BitVec 256) :
    let r := (p.request n k s).val
    erase (p.signer.step n k s x) = visit (offered i r) (selected i r) n k () x := by
  simp only [Policy.signer, Policy.step_accept, visit, rule, Bool.false_eq_true,
    if_false, offered, selected, mem_filter, mem_univ, true_and]
  split_ifs <;> rfl

/-- The strict scan has exactly the fixed-carry failure probability even
when future requests depend on all earlier answers. -/
theorem Policy.signer_eq (p : Policy i S) (hi : i < 4) (n k : ℕ) (s : S)
    (hc : c < newCT i) : failure p.signer.step n k s = baseline i c n k :=
  history_eq p.signer.step (fun r : Fin (newCT i) => visit (offered i r) (selected i r))
    p.request (fun a b => same hi a.isLt b.isLt) (agree p) n k s ⟨c, hc⟩

/-- On the same tape, replacing strict tests by covering tests can only
stop the scan earlier with a success. -/
theorem Policy.stops_strict (p : Policy i S) (n k : ℕ) (s : S)
    (tape : Fin n → BitVec 256) (fail : exhausted p.step n k s tape = true) :
    exhausted p.signer.step n k s tape = true := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      let r := (p.request n k s).val
      by_cases h : Draw.accept i r (fun _ => true) (tape 0) = true
      · have no : ¬ Draw.accept i r (rule i (p.wide n k s)) (tape 0) = true := by
          intro a
          simp [exhausted, step_accept, show (p.request n k s).val = r from rfl, h, a] at fail
        have no' : ¬ Draw.accept i r (strict i) (tape 0) = true := fun a => no (passes a _)
        rw [exhausted, step_accept, if_pos h, if_neg no] at fail
        rw [exhausted, step_accept, signer, if_pos h, show rule i false = strict i from rfl, if_neg no']
        exact ih k _ _ fail
      · rw [exhausted, step_accept, if_neg h] at fail
        rw [exhausted, step_accept, signer, if_neg h]
        exact ih (k+1) _ _ fail

theorem Policy.failure_le (p : Policy i S) (hi : i < 4) (n k : ℕ) (s : S)
    (hc : c < newCT i) : failure p.step n k s ≤ baseline i c n k := by
  rw [← p.signer_eq hi n k s hc]
  apply expect_le_expect
  intro tape _
  by_cases h : exhausted p.step n k s tape = true
  · rw [if_pos h, if_pos (p.stops_strict n k s tape h)]
  · rw [if_neg h]
    split <;> simp

#print axioms uniform_low
#print axioms same
#print axioms strict_bound
#print axioms Policy.step_accept
#print axioms Policy.signer_eq
#print axioms Policy.stops_strict
#print axioms Policy.failure_le
end Uniform2752.CarryPath
