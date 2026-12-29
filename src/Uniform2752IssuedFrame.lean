import Uniform2752RunFrame
import Uniform2752TraceImage

/-!
The ordered HASH requests of one attempt on the refreshed salt tape. The protected seed
fixes the message query even when the outside table changes. Its fresh answer selects the
visit. Only the resulting run must be covered to transfer the entire query list and all its
answers from the comparison frame to a selective repaint.
-/

namespace Uniform2752
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded issuedOf)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] message seed index stream msg

/-- Agreement on the calls of a run preserves their order and multiplicity. -/
theorem Asked.calls_on_calls {α : Type} (h t : Hash) (p : OracleComp HashSpec α)
    (agree : ∀ q ∈ calls h p, t q = h q) :
    calls t p = calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: calls t (k (t q)) = q :: calls h (k (h q))
    rw [agree q (List.mem_cons_self ..)]
    exact congrArg (List.cons q) (ih (h q) fun u hu => agree u (List.mem_cons_of_mem _ hu))

namespace Refresh
variable {D : Finset Query} {s : MachineState} {m : Message} {N n : ℕ} [NeZero N]
    {Pl Out : Type} {J : Job Pl Out} {fs : History Pl}
    {x y : Env D N} {locked : Set D} {h t : Hash}
    {keep : BitVec 256 → Set D} {o : Fresh D}

/-- Read the current index, then only the calls of the selected visit. -/
theorem Visible.issued (read : Visible s n x h) (loaded : Loaded s m)
    (len : N ≤ 2^64) (hn : n < N) (J : Job Pl Out) (fs : History Pl) :
    issuedOf J m (baseOf s h) N h n fs =
      index s (extend D ∅ x.1) (N - (n+1)) ::
        (match J.select fs (x.2 (pos N n)) with
         | none => []
         | some p => Asked.calls h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n)
             (x.2 (pos N n)) p)) := by
  have base : baseOf s h = baseOf s (extend D ∅ x.1) :=
    congrArg start (read.outside _ (seed_out s))
  rw [issuedOf, base, nonce_index loaded len _ n hn]
  have answer : h (index s (extend D ∅ x.1) (N - (n+1))) = x.2 (pos N n) :=
    read.salt (pos N n) (by simp only [pos]; omega)
  rw [answer]
  rfl

/-- Keeping the seed fixes the original scan address. Its answer is the fresh digest,
independently of the selector and of the calls made by a paid visit. -/
theorem Visible.fresh_index (read : Visible s n (refresh keep n x o) h)
    (fixed : Kept (keep o.1) (seed s)) (hn : n < N) :
    baseOf s h = baseOf s (extend D ∅ x.1) ∧
      h (index s (extend D ∅ x.1) (N - (n+1))) = o.1 := by
  have same : extend D ∅ (refresh keep n x o).1 (seed s) = extend D ∅ x.1 (seed s) := by
    by_cases hs : seed s ∈ D
    · simp only [extend, dif_pos hs]
      exact paintFree _ _ _ (fixed hs)
    · simp only [extend, dif_neg hs]
  refine ⟨congrArg start ((read.outside _ (seed_out s)).trans same), ?_⟩
  rw [index, ← same, ← index]
  exact (read.salt (pos N n) (by simp only [pos]; omega)).trans (current keep n x o)

/-- The new digest determines whether the scan ends after this single call. -/
theorem Visible.issued_refresh (read : Visible s n (refresh keep n x o) h)
    (fixed : Kept (keep o.1) (seed s)) (loaded : Loaded s m)
    (len : N ≤ 2^64) (hn : n < N) (J : Job Pl Out) (fs : History Pl) :
    issuedOf J m (baseOf s h) N h n fs = index s (extend D ∅ x.1) (N - (n+1)) ::
      (match J.select fs o.1 with
       | none => []
       | some p => Asked.calls h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n) o.1 p)) := by
  obtain ⟨base, answer⟩ := read.fresh_index fixed hn
  rw [issuedOf, base, nonce_index loaded len _ n hn, answer]
  rfl

/-- The next lock and visible prefix preserve both the query list and every answer on it. -/
theorem Free.issued_eq (same : Free locked n x y) (seen : Visible s n x h)
    (other : Visible s n y t) (ok : RunCovers J s n fs x locked h)
    (loaded : Loaded s m) (len : N ≤ 2^64) (hn : n < N) :
    issuedOf J m (baseOf s t) N t n fs = issuedOf J m (baseOf s h) N h n fs ∧
      ∀ q ∈ issuedOf J m (baseOf s h) N h n fs, t q = h q := by
  have addr : ∀ i, index s (extend D ∅ y.1) i = index s (extend D ∅ x.1) i := by
    intro i
    rw [index, same.extend_eq ok.seed_ok, ← index]
  have wire (i : Fin N) (hi : i.val < N - n) :
      t (index s (extend D ∅ x.1) i.val) = h (index s (extend D ∅ x.1) i.val) := by
    have at_y := other.salt i hi
    rw [addr] at at_y
    exact at_y.trans ((same.earlier i hi).trans (seen.salt i hi).symm)
  have base : baseOf s (extend D ∅ y.1) = baseOf s (extend D ∅ x.1) :=
    congrArg start (same.extend_eq ok.seed_ok)
  have hi : (pos N n).val < N - n := by simp only [pos]; omega
  rw [other.issued loaded len hn, seen.issued loaded len hn, addr, same.earlier _ hi, base]
  cases pick : J.select fs (x.2 (pos N n)) with
  | none =>
    refine ⟨rfl, ?_⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact wire _ hi
  | some p =>
    have agree : ∀ q ∈ Asked.calls h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n)
        (x.2 (pos N n)) p), t q = h q := by
      intro q call
      obtain ⟨inside, outside⟩ := ok.reads p pick q call
      by_cases family : q ∈ Set.range (message s)
      · obtain ⟨i, hbefore, rfl⟩ := inside family
        exact wire i hbefore
      · rw [other.outside _ family, seen.outside _ family]
        exact same.extend_eq (outside family)
    refine ⟨congrArg (List.cons _) (Asked.calls_on_calls h t _ agree), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | tail
    · exact wire _ hi
    · exact agree q tail

/-- The trace analogue of `eqFrame_run`. Coverage is needed only on the comparison run. -/
theorem eqFrame_issued (safe : ∀ a, locked ⊆ keep a)
    (read : Visible s n (refresh keep n x o) h)
    (ok : RunCovers J s n fs (refresh (fun _ => locked) n x o) (locked ∪ (keep o.1)ᶜ)
      (prefixHash s n (refresh (fun _ => locked) n x o)))
    (loaded : Loaded s m) (len : N ≤ 2^64) (hn : n < N) :
    let u := prefixHash s n (refresh (fun _ => locked) n x o)
    issuedOf J m (baseOf s h) N h n fs = issuedOf J m (baseOf s u) N u n fs ∧
      ∀ q ∈ issuedOf J m (baseOf s u) N u n fs, h q = u q :=
  (refresh_agree safe n x o).issued_eq (prefix_visible len s n _) read ok loaded len hn

#print axioms Asked.calls_on_calls
#print axioms Visible.issued
#print axioms Visible.fresh_index
#print axioms Visible.issued_refresh
#print axioms Free.issued_eq
#print axioms eqFrame_issued
end Refresh
end
end Uniform2752
