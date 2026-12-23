import Uniform2754LightScreenSaltRead

/-! UNTESTED. The first salt the machine reads at signing is the installed start `r m`, and the stream queries that follow decode to the fibre table at `r m + i`.

The signing machine starts from `initialState candidate .sign (sk,m)`; its first hash query is `Startup.salt` of that state, which is `secretAt sk m` by definition. Its reply `a` fixes the stream: query `i` is
`Startup.stream (initialState ...) a i` (`readStream`), a framed query whose merged answer is `fib ((start a + i, m), T (start a + i, m))` (`atStream`, for every hash `g`). Here `g` is the table of the patched
search, so `liveHash` is `mergeH g fib T` definitionally; `liveHash_refreshed_salt` gives `start a = r m` at `a = liveHash (secretAt sk m)`. `stream_refreshed` states the decoded stream answer at that `a`: it is
`T (r m + i, m)`, for the decoder `dec` with `fib` and `T` in the supports of `SF dec` and `ST dec`. The two pick premises `hl`, `hr` are those of `liveHash_refreshed_salt`, not proved here. -/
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
set_option maxHeartbeats 400000
set_option maxRecDepth 3600

variable {D : Finset Query} (ok : Salted.Contains D)
variable (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)

/-- UNTESTED. The first salt query of the signing machine is `secretAt`. -/
theorem first_salt (sk : SecretKey) (m : Message) :
    Startup.salt (initialState candidate .sign (sk,m)) = secretAt sk m := rfl

/-- UNTESTED. Decoded stream answer of the live hash of a refreshed key, at the first salt the machine reads. -/
theorem stream_refreshed (dec : BitVec 256 → Option Answer) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab)
    (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec))
    (v : Sites → Ans) (y : Ans) (m : Message) (i : Word)
    (hl : ∀ j, qLow (((search (factory sites roots cb)).order.left x.1.1).pick
        (Salted.fill ok x.1.1 x.1.2 r) j).val ≠ 2)
    (hr : ∀ t j, qLow (((search (factory sites roots cb)).order.root x.1.1).pick t j).val ≠ 2) :
    dec (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y
        (Startup.stream (initialState candidate .sign (x.1.1,m))
          (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) i)) =
      T (r m + (i.toNat : Salt), m) := by
  have s := liveHash_refreshed_salt ok sites roots cb x r fib T v y m hl hr
  have e := atStream (table ((search (factory sites roots cb)).patched (Salted.refreshed ok x r).1 v y)) fib T dec hf hT x.1.1 m
    (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) i
  rw [s] at e
  exact e

#print axioms first_salt
#print axioms stream_refreshed
end
end Alias29.Shortage.Replay
