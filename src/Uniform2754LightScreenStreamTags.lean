import Uniform2754LightScreenStream
import Uniform2754LightScreenPickLeft
import Uniform2754LightScreenRootTag

/-! UNTESTED. The two pick premises of `liveHash_refreshed_salt` and `stream_refreshed` hold for the actual search, so both statements lose them.

Left: `prepared sites sk` is `make ...` over the physical placement, `makeDet` gives `Determined`, whose first clause says every left pick is a pick of the physical placement at some index; every pick of
the physical placement is plain (`physical_pick_plain`), so every left pick is not salt-tagged (`hl_actual`). Root: the actual root placement is `Final.placement` of the projected plan tree, and every pick of
`Final.placement` is a repeat query, plain by `root_pick_plain` (`hr_actual`). Hence `liveHash_refreshed_salt_actual` and `stream_refreshed_actual`, with no pick premise. The root equality is by unification of
the definition of `search`, as in `keygen_liveHash_refreshed_actual`. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open Final Alias29.Contest
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)

/-- UNTESTED. No left pick of the actual search is salt-tagged. -/
theorem hl_actual (sk : SecretKey) (t : D → Ans) (j : Sites) :
    qLow ((((search (factory sites roots cb)).order.left sk).pick t j).val) ≠ 2 := by
  have det : Determined (prepared sites sk).toSchedule := makeDet _ _ _ _ _ _
  obtain ⟨i,e⟩ := det.1 t j
  have h2 := physical_pick_plain sites (layer D sk) t i
  have h3 : qLow (((prepared sites sk).toSchedule.left.pick t j).val) ≠ 2 := by
    rw [e]
    exact h2
  exact h3

/-- UNTESTED. No root pick of the actual search is salt-tagged. -/
theorem hr_actual (sk : SecretKey) (t : D → Ans) (j : Unit) :
    qLow ((((search (factory sites roots cb)).order.root sk).pick t j).val) ≠ 2 :=
  root_pick_plain _ roots (stable_pair ((factory sites roots cb).fresh sk)) t j

variable (ok : Salted.Contains D)

/-- UNTESTED. The live hash at the secret address of a refreshed key reads the installed start, with no pick premise. -/
theorem liveHash_refreshed_salt_actual (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab)
    (v : Sites → Ans) (y : Ans) (m : Message) :
    start (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) = r m :=
  liveHash_refreshed_salt ok sites roots cb x r fib T v y m
    (fun j => hl_actual sites roots cb x.1.1 _ j) (fun t j => hr_actual sites roots cb x.1.1 t j)

/-- UNTESTED. The decoded stream answer at the first salt of the signing machine, with no pick premise. -/
theorem stream_refreshed_actual (dec : BitVec 256 → Option Answer) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab)
    (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec))
    (v : Sites → Ans) (y : Ans) (m : Message) (i : Word) :
    dec (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y
        (Startup.stream (initialState candidate .sign (x.1.1,m))
          (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y (secretAt x.1.1 m)) i)) =
      T (r m + (i.toNat : Salt), m) :=
  stream_refreshed ok sites roots cb dec x r fib T hf hT v y m i
    (fun j => hl_actual sites roots cb x.1.1 _ j) (fun t j => hr_actual sites roots cb x.1.1 t j)

#print axioms hl_actual
#print axioms hr_actual
#print axioms liveHash_refreshed_salt_actual
#print axioms stream_refreshed_actual
end
end Alias29.Shortage.Replay
