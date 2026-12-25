import RefreshFrame2752

/-! A test at 2^25 attempts. Skip on a zero salt answer, otherwise
read one outside query selected by that answer and retry if its value
is zero. A fixed all-zero outside table retries on every non-skip.
The local bound below averages over the actual selective refresh.
This is a test job, with no claim about candidate rates. -/

namespace Uniform2752.Refresh.Check
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message

variable {D : Finset Query} {s : MachineState} {m : Message} {n : ℕ}

/-- The outside query need not be injective in the salt answer. -/
structure Route (s : MachineState) (D : Finset Query) where
  query : BitVec 256 → D
  outside : ∀ a, (query a).val ∉ Set.range (message s)
  separate : ∀ a, (query a).val ≠ seed s

variable (r : Route s D)

private def answer (b : BitVec 256) : Stage ⊕ Unit :=
  if b = 0 then .inl .first else .inr ()

def job : Job Unit Unit where
  select _ a := if a = 0 then none else some ()
  visit _ a _ := hQuery (r.query a).val >>= fun b =>
    pure (answer b)

def locked (s : MachineState) (D : Finset Query) : Set D := {d | d.val = seed s}

def keep (a : BitVec 256) : Set D := {r.query a}ᶜ

private theorem safe (a : BitVec 256) : locked s D ⊆ keep r a := by
  rintro d (hd : d.val = seed s) (e : d = r.query a)
  exact r.separate a (e ▸ hd)

private theorem only_query (a : BitVec 256) (salt : Salt) (q : Query) :
    q ∈ footprint (liftM ((job r).visit salt a ()) : OracleComp World (Stage ⊕ Unit)) →
      q = (r.query a).val := by
  let k := fun b : BitVec 256 => (pure (answer b) :
    OracleComp HashSpec (Stage ⊕ Unit))
  change q ∈ footprint (liftM (hQuery (r.query a).val >>= k) : OracleComp World _) → _
  simp only [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind]
  change q ∈ footprint ((liftM (World.query (.inr (r.query a).val)) : OracleComp World _) >>=
    fun v => liftM (k v)) → _
  rw [mem_footprint_query_inr]
  simp [k]

variable {N : ℕ} [NeZero N] (fs : History Unit) (x : Env D N) (o : Fresh D)

private theorem covers (n : ℕ) :
    Covers (job r) s n fs (refresh (fun _ => locked s D) n x o)
      (locked s D ∪ (keep r o.1)ᶜ) := by
  refine ⟨fun _ => Or.inl rfl, ?_⟩
  intro p _ q hq
  cases p
  rw [current] at hq
  obtain rfl := only_query r _ _ q hq
  exact ⟨fun h => (r.outside o.1 h).elim,
    fun _ _ => Or.inr fun miss => miss (Subtype.ext rfl)⟩

private theorem run_query (h : Hash) (salt : Salt) (a : BitVec 256) :
    evalWithAnswerFn h ((job r).visit salt a ()) =
      answer (h (r.query a).val) := by
  change evalWithAnswerFn h (hQuery (r.query a).val >>= fun b =>
    pure (answer b)) = _
  rw [evalWithAnswerFn_bind]
  rfl

private theorem result (len : N ≤ 2^64) (n : ℕ) :
    frame (job r) s n fs (locked s D) x o =
      if o.1 = 0 then .skip fs
      else if o.2 (r.query o.1) = 0 then .retry (((), .first) :: fs) else .issue := by
  let z := refresh (fun _ => locked s D) n x o
  have read := (prefix_visible len s n z).outside _
    (r.outside o.1)
  have eq : prefixHash s n z (r.query o.1).val = o.2 (r.query o.1) := by
    rw [read]
    have fresh : r.query o.1 ∉ locked s D := r.separate o.1
    simp [extend, z, refresh, paint, fresh, (r.query o.1).property]
  have run (salt : Salt) : evalWithAnswerFn (prefixHash s n z) ((job r).visit salt o.1 ()) =
      answer (o.2 (r.query o.1)) := by
    rw [run_query, eq]
  change attempt (job r) s n fs z (prefixHash s n z) = _
  have here : z.2 (pos N n) = o.1 := current _ _ _ _
  have sel : (job r).select fs o.1 = if o.1 = 0 then none else some () := rfl
  simp only [attempt, here, sel]
  by_cases a : o.1 = 0
  · rw [if_pos a, if_pos a]
  · simp only [if_neg a, run, answer]
    split_ifs <;> rfl

private theorem zero_mass :
    (𝔼 a : BitVec 256, if a = 0 then (1 : ℝ) else 0) = 1 / 2^256 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_bitVec]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_pow, Nat.cast_ofNat]

private theorem outside_mass (i : D) :
    (𝔼 u : D → BitVec 256, if u i = 0 then (1 : ℝ) else 0) = 1 / 2^256 := by
  let j : Unit ↪ D := ⟨fun _ => i, fun _ _ _ => rfl⟩
  refine (restriction_average j (fun u => if u () = 0 then (1 : ℝ) else 0)).trans ?_
  exact (Fintype.expect_equiv (Equiv.funUnique Unit (BitVec 256)) _
    (fun a => if a = 0 then (1 : ℝ) else 0) (fun _ => rfl)).trans zero_mass

/-- Allow any implementation of the refreshed oracle with the correct
outside answers and salt prefix. In particular `prefix_visible` supplies
one at every sample. -/
theorem rates (x : Env D (2^25)) (loaded : Loaded s m) (hn : n < 2^25) (h : Fresh D → Hash)
    (visible : ∀ u, Visible s n (refresh (keep r) n x u) (h u)) :
    let visit := fun u => Loop.step (job r) m (baseOf s (h u)) (2^25) (h u) n fs
    (𝔼 u, (skipped (visit u) : ℝ)) = 1 / 2^256 ∧
    (𝔼 u, (retried (visit u) : ℝ)) ≤ 1 / 2^256 := by
  intro visit
  have eq (u : Fresh D) := (eqFrame (safe r) (visible u) (covers r fs x u n)
    loaded (by decide +kernel) hn).trans (result r fs x u (by decide +kernel) n)
  constructor
  · refine Eq.trans ?_ zero_mass
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [← Fintype.expect_const (ι := D → BitVec 256) (if a = 0 then (1 : ℝ) else 0)]
    refine Finset.expect_congr rfl fun u _ => ?_
    simp only [visit, eq]
    split_ifs <;> simp [skipped]
  · rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_le Finset.univ_nonempty ?_
    intro a _
    refine le_trans ?_ (outside_mass (r.query a)).le
    refine Finset.expect_le_expect fun u _ => ?_
    simp only [visit, eq]
    split_ifs <;> simp [retried]

#print axioms rates
end
end Uniform2752.Refresh.Check
