import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowRun7B2Open
import Uniform2754PairedLowRun7B10X0
import Uniform2754PairedLowRun7B9X0
import Uniform2754PairedLowRun7B8X0
import Uniform2754PairedLowRun7B7X0
import Uniform2754PairedLowRun7B6X0
import Uniform2754PairedLowRun7B6X4
import Uniform2754PairedLowRun7B5X0
import Uniform2754PairedLowRun7B5X3
import Uniform2754PairedLowRun7B4X0
import Uniform2754PairedLowRun7B4X4
import Uniform2754PairedLowRun7B3X0
import Uniform2754PairedLowRun7B3X5
import Uniform2754PairedLowRun7B2X0
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace Run7B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 1) result := by
  refine layerLe (q:=7) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run7B10
namespace Run7B9
def schedule := slot Run7B10.schedule 9 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 2) result := by
  refine layerLe (q:=7) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B10.schedule) (by decide) Run7B10.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B9.checked (by decide) (by decide) (fun _ => Run7B10.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run7B9
namespace Run7B8
def schedule := slot Run7B9.schedule 8 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 3) result := by
  refine layerLe (q:=7) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B9.schedule) (by decide) Run7B9.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B9.at8 (by decide) (by decide) (fun _ => Run7B9.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run7B8
namespace Run7B7
def schedule := slot Run7B8.schedule 7 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 4) result := by
  refine layerLe (q:=7) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B8.schedule) (by decide) Run7B8.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B7.checked (by decide) (by decide) (fun _ => Run7B8.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run7B7
namespace Run7B6
def schedule := slot Run7B7.schedule 6 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 5) result := by
  refine layerLe (q:=7) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B7.schedule) (by decide) Run7B7.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B7.at6 (by decide) (by decide) (fun _ => Run7B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
end Run7B6
namespace Run7B5
def schedule := slot Run7B6.schedule 5 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 6) result := by
  refine layerLe (q:=7) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B6.schedule) (by decide) Run7B6.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B7.at5 (by decide) (by decide) (fun _ => Run7B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
end Run7B5
namespace Run7B4
def schedule := slot Run7B5.schedule 4 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 7) result := by
  refine layerLe (q:=7) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B5.schedule) (by decide) Run7B5.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B7.at4 (by decide) (by decide) (fun _ => Run7B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
end Run7B4
namespace Run7B3
def schedule := slot Run7B4.schedule 3 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 8) result := by
  refine layerLe (q:=7) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B4.schedule) (by decide) Run7B4.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B7.at3 (by decide) (by decide) (fun _ => Run7B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 5
  · exact cut part0 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
end Run7B3
namespace Run7B2
def schedule := slot Run7B3.schedule 2 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 9) result := by
  refine layerLe (q:=7) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run7B3.schedule) (by decide) Run7B3.below
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B7.at2 (by decide) (by decide) (fun _ => Run7B3.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run7B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.Run7B2
theorem replay7 : ReplayBound 7 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.Run7B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run7B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run7B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay7
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
