import Uniform2752Loop
import HonestSaltProbability

/-! Section 3.2. Run the loop with its seed query and expose one
message answer per attempt. Visits may read the current or earlier
message answers and any query outside this message family. -/

namespace Uniform2752.Loop
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false

variable {Pl Out : Type} {s : MachineState} {m : Message} {top slots : ℕ}

/-- Only the four message words are needed to align the two formats. -/
def Loaded (s : MachineState) (m : Message) : Prop :=
  ∀ i < 4, s.getMem (BitVec.ofNat 64 (48+8*i)) = m.extractLsb' (64*i) 64

theorem message_eq (loaded : Loaded s m) (r : Salt) :
    msg r m = message s r := by
  unfold msg message block
  have m0 : s.getMem 48 = m.extractLsb' 0 64 := loaded 0 (by decide)
  have m1 : s.getMem 56 = m.extractLsb' 64 64 := loaded 1 (by decide)
  have m2 : s.getMem 64 = m.extractLsb' 128 64 := loaded 2 (by decide)
  have m3 : s.getMem 72 = m.extractLsb' 192 64 := loaded 3 (by decide)
  simp only [m0, m1, m2, m3]
  refine congrArg (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 _) ?_
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

attribute [local irreducible] msg message seed stream index footprint

def baseOf (s : MachineState) (h : Hash) := start (h (seed s))

theorem nonce_index (loaded : Loaded s m) (len : top ≤ 2^64)
    (h : Hash) (n : ℕ) (hn : n < top) :
    msg (nonce (baseOf s h) top n) m = index s h (top - (n+1)) := by
  rw [message_eq loaded]
  have i : top - (n+1) < top := by omega
  rw [index, stream_index len s (h (seed s)) ⟨_,i⟩]
  rw [nonce, show top - 1 - n = top - (n+1) by omega]
  rfl

variable (J : Job Pl Out)

def seeded (s : MachineState) (m : Message) (top slots : ℕ) : OracleComp HashSpec (Option Out) :=
  hQuery (seed s) >>= fun a => loop J m (start a) top slots top 0 []

def fixedVisit (s : MachineState) (m : Message) (top : ℕ) (h : Hash) :=
  visitAt J m (baseOf s h) top h

theorem seeded_iff (s : MachineState) (m : Message) (top slots : ℕ) (h : Hash) :
    (evalWithAnswerFn h (seeded J s m top slots)).isNone = true ↔
      exhausted (fixedVisit J s m top h) top slots [] (fun _ => ()) = true := by
  exact gaveUp_iff J m (baseOf s h) top slots h top 0 [] (Nat.zero_le _)

/-- Only inspect a visit when the current digest selects its place.
The placement may depend on every entry in the failure history. -/
def Reads (s : MachineState) (m : Message) (top : ℕ) (h : Hash) : Prop :=
  ∀ n < top, ∀ (fs : History Pl) (place : Pl),
    let salt := nonce (baseOf s h) top n
    let raw := h (msg salt m)
    J.select fs raw = some place → ∀ q,
    q ∈ footprint (liftM (J.visit salt raw place) : OracleComp World (Stage ⊕ Out)) →
    q ∈ Set.range (message s) → ∃ i < top - n, q = index s h i

private theorem seed_outside (s : MachineState) : seed s ∉ Set.range (message s) :=
  fun ⟨r,e⟩ => seed_ne s r e

theorem local_step (loaded : Loaded s m) (len : top ≤ 2^64) (h : Hash)
    (reads : Reads J s m top h) : LocalStep s top slots (fixedVisit J s m top) h := by
  intro n hn k hk fs seen known
  have base : baseOf s seen = baseOf s h := congrArg start (known.outside _ (seed_outside s))
  have cur : seen (msg (nonce (baseOf s h) top n) m) =
      h (msg (nonce (baseOf s h) top n) m) := by
    rw [nonce_index loaded len h n hn]
    exact known.prior _ (by omega)
  unfold fixedVisit visitAt step
  rw [base, cur]
  cases sel : J.select fs (h (msg (nonce (baseOf s h) top n) m)) with
  | none => rfl
  | some place =>
    have same : evalWithAnswerFn seen (J.visit (nonce (baseOf s h) top n)
        (h (msg (nonce (baseOf s h) top n) m)) place) =
        evalWithAnswerFn h (J.visit (nonce (baseOf s h) top n)
          (h (msg (nonce (baseOf s h) top n) m)) place) := by
      apply eval_on_footprint
      intro q hq
      by_cases hm : q ∈ Set.range (message s)
      · obtain ⟨i,hi,rfl⟩ := reads n hn fs place sel q hq hm
        exact known.prior i hi
      · exact known.outside q hm
    simp only [same]

/-- The fresh draw is exactly the input to the selector. A selected
visit still evaluates with the updated hash, including that answer. -/
theorem sampled_visit (loaded : Loaded s m) (len : top ≤ 2^64)
    (n : ℕ) (hn : n < top) (k : ℕ) (h : Hash) (fs : History Pl) (a : BitVec 256) :
    sampled s top (fixedVisit J s m top) n k (h,fs) a =
      let next := reveal s h (top - (n+1)) a
      match J.select fs a with
      | none => .skip (next,fs)
      | some place =>
        match evalWithAnswerFn next (J.visit (nonce (baseOf s h) top n) a place) with
        | .inl stage => .retry (next,(place,stage) :: fs)
        | .inr _ => .issue := by
  let next := reveal s h (top - (n+1)) a
  have ne : seed s ≠ index s h (top - (n+1)) := by
    rw [← nonce_index loaded len h n hn, message_eq loaded]
    exact (seed_ne s _).symm
  have same : baseOf s next = baseOf s h := congrArg start (reveal_other a ne)
  have here : next (msg (nonce (baseOf s h) top n) m) = a := by
    rw [nonce_index loaded len h n hn]
    exact reveal_here _ _ _ _
  simp only [sampled, fixedVisit, visitAt, step]
  rw [show reveal s h (top - (n+1)) a = next from rfl, same, here]
  cases J.select fs a with
  | none => rfl
  | some place =>
    simp only []
    cases evalWithAnswerFn next (J.visit (nonce (baseOf s h) top n) a place) <;> rfl

/-- A joint event can use an eligibility test outside the message
family. Only the hidden initial environment needs a tape bound.
The fixed-hash premise is on the seeded loop itself. -/
theorem event_le {α : Type} (p : OracleComp HashSpec α) (bad : α → Prop)
    (loaded : Loaded s m) (len : top ≤ 2^64) (eligible : Hash → Prop)
    {bound : ℚ} (nonneg : 0 ≤ bound)
    (paid : ∀ h, eligible (hide s h) →
      Alias29.SignRetry.failure (sampled s top (fixedVisit J s m top)) top slots (hide s h,[]) ≤ bound)
    (reads : ∀ h, eligible (hide s h) → Reads J s m top h)
    (cover : ∀ h, bad (evalWithAnswerFn h p) → eligible (hide s h) ∧
      (evalWithAnswerFn h (seeded J s m top slots)).isNone = true) :
    Pr[bad | withRandomOracle p] ≤ ENNReal.ofReal (bound : ℝ) := by
  have idem (h : Hash) : hide s (hide s h) = hide s h := by
    funext q
    by_cases hq : q ∈ Set.range (message s) <;> simp [hide, hq]
  refine fixed_event_le (slots := slots) s p bad len (fun h => eligible h ∧ hide s h = h)
    (fixedVisit J s m top) (fun _ => []) nonneg ?_
    (fun h ok => local_step J loaded len h (reads h ok.1)) ?_
  · intro h ok
    have price := paid h
    rw [ok.2] at price
    exact price ok.1
  · intro h event
    obtain ⟨ok, miss⟩ := cover h event
    exact ⟨⟨ok,idem h⟩, (seeded_iff J s m top slots h).mp miss⟩

/-- The absolute-rate route for the standalone seeded loop. A proof of
the rates must work for every eligible environment, including earlier
answers preserved in the invariant. -/
theorem absolute (loaded : Loaded s m) (len : top ≤ 2^64) (hn : 2^25 ≤ top) (hk : 25 ≤ slots)
    (safe : Hash × History Pl → Prop)
    (rates : Valid (sampled s top (fixedVisit J s m top)) safe top slots .absolute)
    (init : ∀ h, safe (hide s h,[]))
    (reads : ∀ h, Reads J s m top h) :
    Pr[fun v => v.isNone = true | withRandomOracle (seeded J s m top slots)] ≤
      (1 : ENNReal)/2^395 := by
  refine (event_le J (seeded J s m top slots) (fun v => v.isNone = true) loaded len
    (fun _ => True) (by decide +kernel : (0:ℚ) ≤ 1/2^395)
    (fun h _ => failure_tail_absolute rates hn hk (hide s h,[]) (init h))
    (fun h _ => reads h) (fun _ miss => ⟨trivial,miss⟩)).trans ?_
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

#print axioms sampled_visit
#print axioms event_le
#print axioms absolute
#print axioms message_eq
#print axioms nonce_index
#print axioms seeded_iff
#print axioms local_step
end
end Uniform2752.Loop
