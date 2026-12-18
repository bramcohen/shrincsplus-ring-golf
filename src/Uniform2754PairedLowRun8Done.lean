import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowRun8B2Open
import Uniform2754PairedLowRun8B10X0
import Uniform2754PairedLowRun8B9X0
import Uniform2754PairedLowRun8B8X0
import Uniform2754PairedLowRun8B7X0
import Uniform2754PairedLowRun8B7X4
import Uniform2754PairedLowRun8B6X0
import Uniform2754PairedLowRun8B6X3
import Uniform2754PairedLowRun8B5X0
import Uniform2754PairedLowRun8B5X2
import Uniform2754PairedLowRun8B4X0
import Uniform2754PairedLowRun8B4X3
import Uniform2754PairedLowRun8B3X0
import Uniform2754PairedLowRun8B3X4
import Uniform2754PairedLowRun8B2X0
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace Run8B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 1) result := by
  refine layerLe (q:=8) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run8B10
namespace Run8B9
def schedule := slot Run8B10.schedule 9 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 2) result := by
  refine layerLe (q:=8) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B10.schedule) (by decide) Run8B10.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B9.checked (by decide) (by decide) (fun _ => Run8B10.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run8B9
namespace Run8B8
def schedule := slot Run8B9.schedule 8 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 3) result := by
  refine layerLe (q:=8) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B9.schedule) (by decide) Run8B9.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B9.at8 (by decide) (by decide) (fun _ => Run8B9.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run8B8
namespace Run8B7
def schedule := slot Run8B8.schedule 7 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 4) result := by
  refine layerLe (q:=8) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B8.schedule) (by decide) Run8B8.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.checked (by decide) (by decide) (fun _ => Run8B8.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
end Run8B7
namespace Run8B6
def schedule := slot Run8B7.schedule 6 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 5) result := by
  refine layerLe (q:=8) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B7.schedule) (by decide) Run8B7.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at6 (by decide) (by decide) (fun _ => Run8B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
end Run8B6
namespace Run8B5
def schedule := slot Run8B6.schedule 5 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 6) result := by
  refine layerLe (q:=8) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B6.schedule) (by decide) Run8B6.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at5 (by decide) (by decide) (fun _ => Run8B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  exact cut part2 _ (by omega) (by omega)
end Run8B5
namespace Run8B4
def schedule := slot Run8B5.schedule 4 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 7) result := by
  refine layerLe (q:=8) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B5.schedule) (by decide) Run8B5.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at4 (by decide) (by decide) (fun _ => Run8B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
end Run8B4
namespace Run8B3
def schedule := slot Run8B4.schedule 3 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 8) result := by
  refine layerLe (q:=8) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B4.schedule) (by decide) Run8B4.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at3 (by decide) (by decide) (fun _ => Run8B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
end Run8B3
namespace Run8B2
def schedule := slot Run8B3.schedule 2 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 8 8 9) result := by
  refine layerLe (q:=8) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run8B3.schedule) (by decide) Run8B3.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at2 (by decide) (by decide) (fun _ => Run8B3.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run8B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.Run8B2
theorem replay8 : ReplayBound 8 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.Run8B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run8B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run8B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay8
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
