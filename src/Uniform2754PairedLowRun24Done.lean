import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowRun24B2Open
import Uniform2754PairedLowRun24B10X0
import Uniform2754PairedLowRun24B10X2
import Uniform2754PairedLowRun24B9X0
import Uniform2754PairedLowRun24B9X2
import Uniform2754PairedLowRun24B9X5
import Uniform2754PairedLowRun24B8X0
import Uniform2754PairedLowRun24B8X1
import Uniform2754PairedLowRun24B8X3
import Uniform2754PairedLowRun24B8X6
import Uniform2754PairedLowRun24B7X0
import Uniform2754PairedLowRun24B7X1
import Uniform2754PairedLowRun24B7X2
import Uniform2754PairedLowRun24B7X4
import Uniform2754PairedLowRun24B7X6
import Uniform2754PairedLowRun24B6X0
import Uniform2754PairedLowRun24B6X1
import Uniform2754PairedLowRun24B6X2
import Uniform2754PairedLowRun24B6X4
import Uniform2754PairedLowRun24B6X5
import Uniform2754PairedLowRun24B6X7
import Uniform2754PairedLowRun24B5X0
import Uniform2754PairedLowRun24B5X1
import Uniform2754PairedLowRun24B5X2
import Uniform2754PairedLowRun24B5X4
import Uniform2754PairedLowRun24B5X5
import Uniform2754PairedLowRun24B5X7
import Uniform2754PairedLowRun24B4X0
import Uniform2754PairedLowRun24B4X1
import Uniform2754PairedLowRun24B4X2
import Uniform2754PairedLowRun24B4X4
import Uniform2754PairedLowRun24B4X5
import Uniform2754PairedLowRun24B4X7
import Uniform2754PairedLowRun24B3X0
import Uniform2754PairedLowRun24B3X2
import Uniform2754PairedLowRun24B3X4
import Uniform2754PairedLowRun24B3X6
import Uniform2754PairedLowRun24B3X8
import Uniform2754PairedLowRun24B2X0
import Uniform2754PairedLowRun24B2X4
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace Run24B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 1) result := by
  refine layerLe (q:=24) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  exact cut part2 _ (by omega) (by omega)
end Run24B10
namespace Run24B9
def schedule := slot Run24B10.schedule 9 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 2) result := by
  refine layerLe (q:=24) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B10.schedule) (by decide) Run24B10.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B9.checked (by decide) (by decide) (fun _ => Run24B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 5
  · exact cut part2 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
end Run24B9
namespace Run24B8
def schedule := slot Run24B9.schedule 8 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 3) result := by
  refine layerLe (q:=24) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B9.schedule) (by decide) Run24B9.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B9.at8 (by decide) (by decide) (fun _ => Run24B9.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run24B8
namespace Run24B7
def schedule := slot Run24B8.schedule 7 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 4) result := by
  refine layerLe (q:=24) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B8.schedule) (by decide) Run24B8.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.checked (by decide) (by decide) (fun _ => Run24B8.bounded)) ?_ broadOK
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
end Run24B7
namespace Run24B6
def schedule := slot Run24B7.schedule 6 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 5) result := by
  refine layerLe (q:=24) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B7.schedule) (by decide) Run24B7.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at6 (by decide) (by decide) (fun _ => Run24B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 7
  · exact cut part5 _ (by omega) (by omega)
  exact cut part7 _ (by omega) (by omega)
end Run24B6
namespace Run24B5
def schedule := slot Run24B6.schedule 5 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 6) result := by
  refine layerLe (q:=24) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B6.schedule) (by decide) Run24B6.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at5 (by decide) (by decide) (fun _ => Run24B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 7
  · exact cut part5 _ (by omega) (by omega)
  exact cut part7 _ (by omega) (by omega)
end Run24B5
namespace Run24B4
def schedule := slot Run24B5.schedule 4 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 7) result := by
  refine layerLe (q:=24) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B5.schedule) (by decide) Run24B5.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at4 (by decide) (by decide) (fun _ => Run24B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 7
  · exact cut part5 _ (by omega) (by omega)
  exact cut part7 _ (by omega) (by omega)
end Run24B4
namespace Run24B3
def schedule := slot Run24B4.schedule 3 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 8) result := by
  refine layerLe (q:=24) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B4.schedule) (by decide) Run24B4.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at3 (by decide) (by decide) (fun _ => Run24B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  by_cases h6 : i.val < 8
  · exact cut part6 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
end Run24B3
namespace Run24B2
def schedule := slot Run24B3.schedule 2 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 24 8 9) result := by
  refine layerLe (q:=24) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run24B3.schedule) (by decide) Run24B3.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at2 (by decide) (by decide) (fun _ => Run24B3.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
end Run24B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.Run24B2
theorem replay24 : ReplayBound 24 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.Run24B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run24B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run24B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
