import Uniform2754PairedLowTrim
import Uniform2754PairedLowCache
import Uniform2752PairedLowFree
set_option autoImplicit false

/- Template for the 2,754 Run10B2Cost / Run10B2Depth2 / Run10B2Depth3 modules, parametric over the sheet.
Those three check five stored table digits (p000_f0k1 = 83043628188965342691080936, ...) of
`trimStage Profile17B7.data 10 8 2 Run10B3.result`. The data table `Profile17B7.data`, the source rate function
and the five literals are the 2,754 price sheet and are NOT invented here: a 2,752 instance supplies its own
data, source and checkpoint list (generated from the 2,752 sheet). `Checkpoint`/`checksHold` is the shape of
the five theorems; `depth2_raw`/`depth3_raw` are the table-free pipelines (layerFree with a pick row) of
Depth2/Depth3. No numeral occurs in this file. Imports: Trim and Cache (main); `Uniform2752PairedLowFree` (my draft). -/
namespace Alias29.PairLite.Tape.P1.Compact.Cost2752
open FastRows Alias29.PairLite.Tape.P1 Alias29.PairLite.Tape.P1.Free2752
set_option maxRecDepth 66000

/-- One checked digit: `raw false f k x y z + 1 = val`. -/
structure Checkpoint where
  f : Nat
  k : Nat
  x : Nat
  y : Nat
  z : Nat
  val : Nat

def Checkpoint.holds (c : Checkpoint) (raw : Rates) : Prop := raw false c.f c.k c.x c.y c.z + 1 = c.val

instance (c : Checkpoint) (raw : Rates) : Decidable (c.holds raw) :=
  inferInstanceAs (Decidable (raw false c.f c.k c.x c.y c.z + 1 = c.val))

/-- All checkpoints of a list hold (decidable, so `decide +kernel` applies per instance). -/
def checksHold (raw : Rates) (cs : List Checkpoint) : Bool :=
  cs.all fun c => decide (c.holds raw)

theorem holds_of_checksHold {raw : Rates} {cs : List Checkpoint} (h : checksHold raw cs = true)
    {c : Checkpoint} (hc : c ∈ cs) : c.holds raw := by
  unfold checksHold at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h c hc)

/-- Stage cost test (Run10B2Cost): the stage `b` on top of a source rate function. -/
def stageRaw (T : Data) (q D b : Nat) (source : Rates) : Rates := trimStage T q D b source

/-- Depth 2 (Run10B2Depth2): one table-free layer `keep3` between stage 3 and stage 2. -/
def depth2Raw (T : Data) (q D : Nat) (keep3 : PickRow) (src4 : Rates) : Rates :=
  trimStage T q D 2 (layerFree keep3 (trimStage T q D 3 src4))

/-- Depth 3 (Run10B2Depth3): table-free layers `keep4`, `keep3` above stage 2. -/
def depth3Raw (T : Data) (q D : Nat) (keep4 keep3 : PickRow) (src5 : Rates) : Rates :=
  trimStage T q D 2 (layerFree keep3 (trimStage T q D 3 (layerFree keep4 (trimStage T q D 4 src5))))

end Alias29.PairLite.Tape.P1.Compact.Cost2752
