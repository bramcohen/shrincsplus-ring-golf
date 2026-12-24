import Uniform2754LightScreenLine

/-! UNTESTED. One step of the honest search `ewalk`, against the decoded stream of the signing machine.

`ewalk P m r0 V (n+1) i cache` looks at the point `x = P.line r0 i`: a cached point is skipped; an uncached point with `V (x,m) = some _` ends the walk with `some x` and the cache untouched
(`walk_accept`); an uncached point with `V (x,m) = none` is recorded as rejected and the walk continues at `i+1` (`walk_skip`). These are the unfoldings of the definition. Combined with
`stream_line` (the decoded stream answer at index `i < 2^64` is `T (P.line (r m) i, m)` at the first salt of the refreshed signing machine), the step is decided by the decoded stream:
`some a` gives acceptance (`walk_accept_stream`), `none` gives the skip with the rejected point recorded (`walk_skip_stream`). The cache premise (the point is not cached yet) is explicit, as is the
index bound; nothing is assumed about the signer status. -/
namespace Alias29.TableRun
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
noncomputable section
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- UNTESTED. A cached point is skipped. -/
theorem walk_cached (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) (n i : Nat)
    (cache : G × Msg → Option (Option D)) (a : Option D) (hc : cache (P.line r0 i, m) = some a) :
    ewalk P m r0 V (n+1) i cache = ewalk P m r0 V n (i+1) cache := by
  simp only [ewalk, hc]

/-- UNTESTED. An uncached point with a value ends the walk there. -/
theorem walk_accept (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) (n i : Nat)
    (cache : G × Msg → Option (Option D)) (a : D) (hc : cache (P.line r0 i, m) = none)
    (hv : V (P.line r0 i, m) = some a) :
    ewalk P m r0 V (n+1) i cache = (some (P.line r0 i), cache) := by
  simp only [ewalk, hc, hv]

/-- UNTESTED. An uncached point without a value is recorded as rejected and the walk goes on. -/
theorem walk_skip (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) (n i : Nat)
    (cache : G × Msg → Option (Option D)) (hc : cache (P.line r0 i, m) = none)
    (hv : V (P.line r0 i, m) = none) :
    ewalk P m r0 V (n+1) i cache =
      ewalk P m r0 V n (i+1) (Function.update cache (P.line r0 i, m) (some none)) := by
  simp only [ewalk, hc, hv]

end
end Alias29.TableRun

namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open _root_.Alias29.TableRun
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)

/-- UNTESTED. If the decoded stream answer at index `i` is `some a`, the honest search accepts the point there. -/
theorem walk_accept_stream (P : Prm Salt Answer) (hP : ∀ r i, P.line r i = r + (i : Salt))
    (dec : BitVec 256 → Option Answer) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab)
    (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec))
    (v : Sites → Ans) (y : Ans) (m : Message) (n i : ℕ) (hi : i < 2^64)
    (cache : Salt × Message → Option (Option Answer)) (hc : cache (P.line (r m) i, m) = none) (a : Answer)
    (ha : dec (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y
        (Startup.stream (initialState candidate .sign (x.1.1,m))
          (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) (BitVec.ofNat 64 i))) = some a) :
    ewalk P m (r m) T (n+1) i cache = (some (P.line (r m) i), cache) := by
  have e := stream_line sites roots cb ok P hP dec x r fib T hf hT v y m i hi
  rw [ha] at e
  exact walk_accept P m (r m) T n i cache a hc e.symm

/-- UNTESTED. If the decoded stream answer at index `i` is `none`, the honest search records the point as rejected and continues. -/
theorem walk_skip_stream (P : Prm Salt Answer) (hP : ∀ r i, P.line r i = r + (i : Salt))
    (dec : BitVec 256 → Option Answer) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab)
    (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec))
    (v : Sites → Ans) (y : Ans) (m : Message) (n i : ℕ) (hi : i < 2^64)
    (cache : Salt × Message → Option (Option Answer)) (hc : cache (P.line (r m) i, m) = none)
    (ha : dec (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y
        (Startup.stream (initialState candidate .sign (x.1.1,m))
          (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) (BitVec.ofNat 64 i))) = none) :
    ewalk P m (r m) T (n+1) i cache =
      ewalk P m (r m) T n (i+1) (Function.update cache (P.line (r m) i, m) (some none)) := by
  have e := stream_line sites roots cb ok P hP dec x r fib T hf hT v y m i hi
  rw [ha] at e
  exact walk_skip P m (r m) T n i cache hc e.symm

#print axioms walk_cached
#print axioms walk_accept
#print axioms walk_skip
#print axioms walk_accept_stream
#print axioms walk_skip_stream
end
end Alias29.Shortage.Replay
