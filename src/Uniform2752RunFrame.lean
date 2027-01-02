import RefreshFrame2752
import Uniform2752AskedFootprint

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


section
variable {D : Finset Query} {s : MachineState} {m : Message} {N n : ℕ} [NeZero N]
    {Pl Out : Type} {J : Job Pl Out} {fs : History Pl}
    {x y : Env D N} {locked : Set D} {h t : Hash}

/-- As `Covers`, for the calls of the selected visit under `h` instead of its footprint. -/
structure RunCovers (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
    (x : Env D N) (allowed : Set D) (h : Hash) : Prop where
  seed_ok : Kept allowed (seed s)
  reads : ∀ p, J.select fs (x.2 (pos N n)) = some p → ∀ q,
    q ∈ Uniform2752.Asked.calls h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n)
      (x.2 (pos N n)) p) →
    (q ∈ Set.range (message s) → ∃ i : Fin N, i.val < N - n ∧ q = index s (extend D ∅ x.1) i.val) ∧
    (q ∉ Set.range (message s) → Kept allowed q)

/-- The footprint obligation implies the run obligation at every hash. -/
theorem Covers.run (ok : Covers J s n fs x locked) (h : Hash) : RunCovers J s n fs x locked h :=
  ⟨ok.seed_ok, fun p pick q hq =>
    ok.reads p pick q (Uniform2752.Asked.calls_subset_footprint h _ q hq)⟩
end

variable {D : Finset Query} {s : MachineState} {m : Message} {N n : ℕ} [NeZero N]
    {Pl Out : Type} {J : Job Pl Out} {fs : History Pl}
    {x y : Env D N} {locked : Set D} {h t : Hash}

private theorem agree_run (same : Free locked n x y) (seen : Visible s n x h)
    (other : Visible s n y t) (ok : RunCovers J s n fs x locked h) {p : Pl}
    (pick : J.select fs (x.2 (pos N n)) = some p) :
    let body := J.visit (nonce (baseOf s (extend D ∅ x.1)) N n) (x.2 (pos N n)) p
    evalWithAnswerFn t body = evalWithAnswerFn h body := by
  intro body
  apply Uniform2752.Asked.eval_on_calls
  intro q hq
  obtain ⟨wire,out⟩ := ok.reads p pick q hq
  by_cases fam : q ∈ Set.range (message s)
  · obtain ⟨i,hi,rfl⟩ := wire fam
    have at_y := other.salt i hi
    rw [index, same.extend_eq ok.seed_ok, ← index] at at_y
    exact at_y.trans ((same.earlier i hi).trans (seen.salt i hi).symm)
  · rw [other.outside _ fam, seen.outside _ fam]
    exact same.extend_eq (out fam)

/-- Agreement through the current draw and on the calls of the selected run preserves the whole
decision, including the next place and failure stage. -/
theorem Free.step_run (same : Free locked n x y) (seen : Visible s n x h)
    (other : Visible s n y t) (ok : RunCovers J s n fs x locked h) (loaded : Loaded s m)
    (len : N ≤ 2^64) (hn : n < N) :
    Loop.step J m (baseOf s t) N t n fs = Loop.step J m (baseOf s h) N h n fs := by
  rw [other.step loaded len hn, seen.step loaded len hn]
  have base : baseOf s (extend D ∅ y.1) = baseOf s (extend D ∅ x.1) :=
    congrArg start (same.extend_eq ok.seed_ok)
  have raw := same.earlier (pos N n) (by simp only [pos]; omega)
  simp only [attempt, raw, base]
  cases pick : J.select fs (x.2 (pos N n)) with
  | none => rfl
  | some p => simp only [agree_run same seen other ok pick]

/-- The actual selective repaint gives exactly the comparison decision, with the obligation on the
run of the selected visit under the comparison hash. -/
theorem eqFrame_run {keep : BitVec 256 → Set D} {o : Fresh D}
    (safe : ∀ a, locked ⊆ keep a)
    (read : Visible s n (refresh keep n x o) h)
    (ok : RunCovers J s n fs (refresh (fun _ => locked) n x o) (locked ∪ (keep o.1)ᶜ)
      (prefixHash s n (refresh (fun _ => locked) n x o)))
    (loaded : Loaded s m) (len : N ≤ 2^64) (hn : n < N) :
    Loop.step J m (baseOf s h) N h n fs = frame J s n fs locked x o := by
  have full := prefix_visible len s n (refresh (fun _ => locked) n x o)
  exact ((refresh_agree safe n x o).step_run full read ok loaded len hn).trans
    (full.step loaded len hn J fs)

end
end Uniform2752.Refresh
