import Uniform2754LightScreenStreamTags
import Alias29ColumnTabs

/-! UNTESTED. The i-th stream query of the signing machine agrees with the table at the i-th point of the line of the game.

The honest search walks `P.line r0 i` for `i < P.T` (`ewalk`), and the game of `Alias29External` has `P = config g = params (2^26) ...`, whose `line` is `fun r i => r + (i : Salt)`
(`config_line`, by `rfl`) with `Salt = ZMod (2^92)`. The machine reads stream query `i : Word` and `stream_refreshed_actual` decodes it to `T (r m + (i.toNat : Salt), m)`, with the same addition in `ZMod (2^92)`:
no wrap is lost on the machine side while `i.toNat = i`, which holds for every `n < 2^64`, in particular for every walk index (`T = 2^26`, `walk_index_lt`). `stream_line` is the statement
at index `n`: the decoded stream answer at `BitVec.ofNat 64 n` is the table value at `(P.line (r m) n, m)`, for any `P` whose line is the addition. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)

/-- UNTESTED. The line of the game is the addition of the index to the start. -/
theorem config_line {E : Type} (g : Short2755.Primary.RootGame.Alias29.External.Game E) (r : Salt) (i : ℕ) :
    (Short2755.Primary.RootGame.Alias29.External.config g).line r i = r + (i : Salt) := rfl

/-- UNTESTED. A walk index below `2^26` is below `2^64`. -/
theorem walk_index_lt {n : ℕ} (h : n < 2^26) : n < 2^64 :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide))

/-- UNTESTED. The decoded stream answer at index `n < 2^64` is the table value at the `n`-th point of the line. -/
theorem stream_line (P : Prm Salt Answer) (hP : ∀ r i, P.line r i = r + (i : Salt))
    (dec : BitVec 256 → Option Answer) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab)
    (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec))
    (v : Sites → Ans) (y : Ans) (m : Message) (n : ℕ) (hn : n < 2^64) :
    dec (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y
        (Startup.stream (initialState candidate .sign (x.1.1,m))
          (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) (BitVec.ofNat 64 n))) =
      T (P.line (r m) n, m) := by
  have e := stream_refreshed_actual sites roots cb ok dec x r fib T hf hT v y m (BitVec.ofNat 64 n)
  rw [e,hP,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]

#print axioms config_line
#print axioms stream_line
end
end Alias29.Shortage.Replay
