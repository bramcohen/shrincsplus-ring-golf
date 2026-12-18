import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowRun19B2Open
import Uniform2754PairedLowRun19B10X0
import Uniform2754PairedLowRun19B10X4
import Uniform2754PairedLowRun19B9X0
import Uniform2754PairedLowRun19B9X2
import Uniform2754PairedLowRun19B9X6
import Uniform2754PairedLowRun19B8X0
import Uniform2754PairedLowRun19B8X2
import Uniform2754PairedLowRun19B8X5
import Uniform2754PairedLowRun19B7X0
import Uniform2754PairedLowRun19B7X1
import Uniform2754PairedLowRun19B7X3
import Uniform2754PairedLowRun19B7X6
import Uniform2754PairedLowRun19B6X0
import Uniform2754PairedLowRun19B6X1
import Uniform2754PairedLowRun19B6X2
import Uniform2754PairedLowRun19B6X4
import Uniform2754PairedLowRun19B6X6
import Uniform2754PairedLowRun19B5X0
import Uniform2754PairedLowRun19B5X1
import Uniform2754PairedLowRun19B5X2
import Uniform2754PairedLowRun19B5X4
import Uniform2754PairedLowRun19B5X6
import Uniform2754PairedLowRun19B4X0
import Uniform2754PairedLowRun19B4X1
import Uniform2754PairedLowRun19B4X2
import Uniform2754PairedLowRun19B4X4
import Uniform2754PairedLowRun19B4X6
import Uniform2754PairedLowRun19B4X8
import Uniform2754PairedLowRun19B3X0
import Uniform2754PairedLowRun19B3X2
import Uniform2754PairedLowRun19B3X5
import Uniform2754PairedLowRun19B3X8
import Uniform2754PairedLowRun19B2X0
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace Run19B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 1) result := by
  refine layerLe (q:=19) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
end Run19B10
namespace Run19B9
def schedule := slot Run19B10.schedule 9 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 2) result := by
  refine layerLe (q:=19) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B10.schedule) (by decide) Run19B10.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B9.checked (by decide) (by decide) (fun _ => Run19B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 6
  · exact cut part2 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run19B9
namespace Run19B8
def schedule := slot Run19B9.schedule 8 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 3) result := by
  refine layerLe (q:=19) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B9.schedule) (by decide) Run19B9.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B9.at8 (by decide) (by decide) (fun _ => Run19B9.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 5
  · exact cut part2 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
end Run19B8
namespace Run19B7
def schedule := slot Run19B8.schedule 7 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 4) result := by
  refine layerLe (q:=19) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B8.schedule) (by decide) Run19B8.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B7.checked (by decide) (by decide) (fun _ => Run19B8.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run19B7
namespace Run19B6
def schedule := slot Run19B7.schedule 6 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 5) result := by
  refine layerLe (q:=19) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B7.schedule) (by decide) Run19B7.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B7.at6 (by decide) (by decide) (fun _ => Run19B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run19B6
namespace Run19B5
def schedule := slot Run19B6.schedule 5 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 6) result := by
  refine layerLe (q:=19) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B6.schedule) (by decide) Run19B6.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B7.at5 (by decide) (by decide) (fun _ => Run19B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run19B5
namespace Run19B4
def schedule := slot Run19B5.schedule 4 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 7) result := by
  refine layerLe (q:=19) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B5.schedule) (by decide) Run19B5.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B7.at4 (by decide) (by decide) (fun _ => Run19B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  by_cases h6 : i.val < 8
  · exact cut part6 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
end Run19B4
namespace Run19B3
def schedule := slot Run19B4.schedule 3 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 8) result := by
  refine layerLe (q:=19) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B4.schedule) (by decide) Run19B4.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B7.at3 (by decide) (by decide) (fun _ => Run19B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 5
  · exact cut part2 _ (by omega) (by omega)
  by_cases h5 : i.val < 8
  · exact cut part5 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
end Run19B3
namespace Run19B2
def schedule := slot Run19B3.schedule 2 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 9) result := by
  refine layerLe (q:=19) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run19B3.schedule) (by decide) Run19B3.below
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B7.at2 (by decide) (by decide) (fun _ => Run19B3.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run19B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.Run19B2
theorem replay19 : ReplayBound 19 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.Run19B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run19B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run19B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay19
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
