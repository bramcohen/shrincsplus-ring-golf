import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowRun15B2Open
import Uniform2754PairedLowRun15B10X0
import Uniform2754PairedLowRun15B10X4
import Uniform2754PairedLowRun15B9X0
import Uniform2754PairedLowRun15B9X3
import Uniform2754PairedLowRun15B8X0
import Uniform2754PairedLowRun15B8X2
import Uniform2754PairedLowRun15B8X6
import Uniform2754PairedLowRun15B7X0
import Uniform2754PairedLowRun15B7X2
import Uniform2754PairedLowRun15B7X5
import Uniform2754PairedLowRun15B6X0
import Uniform2754PairedLowRun15B6X1
import Uniform2754PairedLowRun15B6X3
import Uniform2754PairedLowRun15B6X6
import Uniform2754PairedLowRun15B5X0
import Uniform2754PairedLowRun15B5X1
import Uniform2754PairedLowRun15B5X3
import Uniform2754PairedLowRun15B5X5
import Uniform2754PairedLowRun15B4X0
import Uniform2754PairedLowRun15B4X1
import Uniform2754PairedLowRun15B4X3
import Uniform2754PairedLowRun15B4X6
import Uniform2754PairedLowRun15B3X0
import Uniform2754PairedLowRun15B3X2
import Uniform2754PairedLowRun15B3X5
import Uniform2754PairedLowRun15B2X0
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace Run15B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 1) result := by
  refine layerLe (q:=15) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
end Run15B10
namespace Run15B9
def schedule := slot Run15B10.schedule 9 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 2) result := by
  refine layerLe (q:=15) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B10.schedule) (by decide) Run15B10.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B9.checked (by decide) (by decide) (fun _ => Run15B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
end Run15B9
namespace Run15B8
def schedule := slot Run15B9.schedule 8 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 3) result := by
  refine layerLe (q:=15) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B9.schedule) (by decide) Run15B9.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B9.at8 (by decide) (by decide) (fun _ => Run15B9.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 6
  · exact cut part2 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run15B8
namespace Run15B7
def schedule := slot Run15B8.schedule 7 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 4) result := by
  refine layerLe (q:=15) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B8.schedule) (by decide) Run15B8.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B7.checked (by decide) (by decide) (fun _ => Run15B8.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 5
  · exact cut part2 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
end Run15B7
namespace Run15B6
def schedule := slot Run15B7.schedule 6 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 5) result := by
  refine layerLe (q:=15) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B7.schedule) (by decide) Run15B7.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B7.at6 (by decide) (by decide) (fun _ => Run15B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run15B6
namespace Run15B5
def schedule := slot Run15B6.schedule 5 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 6) result := by
  refine layerLe (q:=15) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B6.schedule) (by decide) Run15B6.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B7.at5 (by decide) (by decide) (fun _ => Run15B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 5
  · exact cut part3 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
end Run15B5
namespace Run15B4
def schedule := slot Run15B5.schedule 4 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 7) result := by
  refine layerLe (q:=15) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B5.schedule) (by decide) Run15B5.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B7.at4 (by decide) (by decide) (fun _ => Run15B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run15B4
namespace Run15B3
def schedule := slot Run15B4.schedule 3 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 8) result := by
  refine layerLe (q:=15) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B4.schedule) (by decide) Run15B4.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B7.at3 (by decide) (by decide) (fun _ => Run15B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 5
  · exact cut part2 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
end Run15B3
namespace Run15B2
def schedule := slot Run15B3.schedule 2 offers
theorem bounded : Bounded result 15 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 15 8 9) result := by
  refine layerLe (q:=15) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run15B3.schedule) (by decide) Run15B3.below
    (trimLe (q:=15) (D:=8) (B:=source) Profile17B7.at2 (by decide) (by decide) (fun _ => Run15B3.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run15B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.Run15B2
theorem replay15 : ReplayBound 15 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.Run15B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run15B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run15B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay15
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
