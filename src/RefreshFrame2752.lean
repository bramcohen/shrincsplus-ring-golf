import RefreshWire2752

/-! Section 3.2. One selected loop visit on the refreshed environment.
The comparison frame uses only the protected answers, earlier salt draws
and the fresh input. For a selective repaint we must check which outside
addresses the selected visit can read. No bound on a visit at a fixed
outside hash is assumed. -/

namespace Uniform2752.Refresh
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2752.Loop
open scoped Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] message seed index stream msg footprint

variable {D : Finset Query} {s : MachineState} {m : Message} {N n : ℕ} [NeZero N]
    {Pl Out : Type} {J : Job Pl Out} {fs : History Pl}
    {x y : Env D N} {locked : Set D} {h t : Hash}

def attempt (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
    (x : Env D N) (h : Hash) : Decision (History Pl) :=
  let a := x.2 (pos N n)
  match J.select fs a with
  | none => .skip fs
  | some p =>
    match evalWithAnswerFn h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n) a p) with
    | .inl stage => .retry ((p,stage) :: fs)
    | .inr _ => .issue

/-- Address obligations apply only to the selected visit. Outside the
message family, unlisted queries in the finite table are excluded.
Within it, the current and all previous draws are allowed. -/
structure Covers (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
    (x : Env D N) (allowed : Set D) : Prop where
  seed_ok : Kept allowed (seed s)
  reads : ∀ p, J.select fs (x.2 (pos N n)) = some p → ∀ q,
    q ∈ footprint (liftM (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n)
      (x.2 (pos N n)) p) : OracleComp World (Stage ⊕ Out)) →
    (q ∈ Set.range (message s) → ∃ i : Fin N, i.val < N - n ∧ q = index s (extend D ∅ x.1) i.val) ∧
    (q ∉ Set.range (message s) → Kept allowed q)

theorem Visible.step (read : Visible s n x h) (loaded : Loaded s m)
    (len : N ≤ 2^64) (hn : n < N) (J : Job Pl Out) (fs : History Pl) :
    Loop.step J m (baseOf s h) N h n fs = attempt J s n fs x h := by
  have base : baseOf s h = baseOf s (extend D ∅ x.1) :=
    congrArg start (read.outside _ (seed_out s))
  have raw : h (msg (nonce (baseOf s (extend D ∅ x.1)) N n) m) = x.2 (pos N n) := by
    rw [nonce_index loaded len _ n hn]
    exact read.salt (pos N n) (by simp only [pos]; omega)
  unfold Loop.step attempt
  rw [base, raw]
  rfl

private theorem agree_visit (same : Free locked n x y) (seen : Visible s n x h)
    (other : Visible s n y t) (ok : Covers J s n fs x locked) {p : Pl}
    (pick : J.select fs (x.2 (pos N n)) = some p) :
    let body := J.visit (nonce (baseOf s (extend D ∅ x.1)) N n) (x.2 (pos N n)) p
    evalWithAnswerFn t body = evalWithAnswerFn h body := by
  intro body
  apply eval_on_footprint
  intro q hq
  obtain ⟨wire,out⟩ := ok.reads p pick q hq
  by_cases fam : q ∈ Set.range (message s)
  · obtain ⟨i,hi,rfl⟩ := wire fam
    have at_y := other.salt i hi
    rw [index, same.extend_eq ok.seed_ok, ← index] at at_y
    exact at_y.trans ((same.earlier i hi).trans (seen.salt i hi).symm)
  · rw [other.outside _ fam, seen.outside _ fam]
    exact same.extend_eq (out fam)

/-- For the continuation argument, agreement through the current draw
and on the selected footprint preserves the whole decision, including
the next place and failure stage. -/
theorem Free.step (same : Free locked n x y) (seen : Visible s n x h)
    (other : Visible s n y t) (ok : Covers J s n fs x locked) (loaded : Loaded s m)
    (len : N ≤ 2^64) (hn : n < N) :
    Loop.step J m (baseOf s t) N t n fs = Loop.step J m (baseOf s h) N h n fs := by
  rw [other.step loaded len hn, seen.step loaded len hn]
  have base : baseOf s (extend D ∅ y.1) = baseOf s (extend D ∅ x.1) :=
    congrArg start (same.extend_eq ok.seed_ok)
  have raw := same.earlier (pos N n) (by simp only [pos]; omega)
  simp only [attempt, raw, base]
  cases pick : J.select fs (x.2 (pos N n)) with
  | none => rfl
  | some p => simp only [agree_visit same seen other ok pick]

/-- The comparison frame repaints *every* unlocked outside coordinate.
`prefixHash` hides the entire unused suffix of the tape. -/
def frame (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
    (locked : Set D) (x : Env D N) (o : Fresh D) :=
  let z := refresh (fun _ => locked) n x o
  attempt J s n fs z (prefixHash s n z)

/-- For a common draw, even the comparison oracle itself agrees on
all queries once the retained prefix agrees. -/
private theorem same_full (same : Free locked (n+1) x y) (o : Fresh D) :
    Free Set.univ n (refresh (fun _ => locked) n x o) (refresh (fun _ => locked) n y o) := by
  constructor
  · intro q _
    by_cases hq : q ∈ locked
    · simp only [refresh, paint, if_pos hq, same.outside hq]
    · simp only [refresh, paint, if_neg hq]
  · intro i hi
    simp only [refresh, Function.update_apply]
    split
    · rfl
    · rename_i ne
      have diff : i.val ≠ N - (n+1) := fun e => ne (Fin.ext e)
      exact same.earlier i (by omega)

omit [NeZero N] in
private theorem same_prefix (same : Free Set.univ n x y) (s : MachineState) :
    prefixHash s n y = prefixHash s n x := by
  have outside : y.1 = x.1 := funext fun _ => same.outside (Set.mem_univ _)
  funext q
  simp only [prefixHash, outside]
  split
  · rename_i mem
    exact same.earlier mem.choose mem.choose_spec.1
  · rfl

/-- At fixed fresh input the comparison decision depends on the
old sample only through the locked answers and previous draws. -/
theorem Free.frame_eq (same : Free locked (n+1) x y) (o : Fresh D)
    (J : Job Pl Out) (s : MachineState) (fs : History Pl) :
    frame J s n fs locked y o = frame J s n fs locked x o := by
  have eq := same_full same o
  have table : (refresh (fun _ => locked) n y o).1 = (refresh (fun _ => locked) n x o).1 :=
    funext fun _ => eq.outside (Set.mem_univ _)
  simp only [frame, attempt, current, table, same_prefix eq s]

/-- The actual selective repaint gives exactly the comparison decision.
The only optional coordinates it may leave untouched are the ones
outside the selected visit's footprint. -/
theorem eqFrame {keep : BitVec 256 → Set D} {o : Fresh D}
    (safe : ∀ a, locked ⊆ keep a)
    (read : Visible s n (refresh keep n x o) h)
    (ok : Covers J s n fs (refresh (fun _ => locked) n x o) (locked ∪ (keep o.1)ᶜ))
    (loaded : Loaded s m) (len : N ≤ 2^64) (hn : n < N) :
    Loop.step J m (baseOf s h) N h n fs = frame J s n fs locked x o := by
  have full := prefix_visible len s n (refresh (fun _ => locked) n x o)
  exact ((refresh_agree safe n x o).step full read ok loaded len hn).trans
    (full.step loaded len hn J fs)

#print axioms Free.step
#print axioms Free.frame_eq
#print axioms eqFrame
end
end Uniform2752.Refresh
