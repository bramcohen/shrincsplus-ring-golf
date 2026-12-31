import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun8B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 8 8 result ≤ 122076069040553093851 * 16^8 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 8 8 result ≤ 28897089601446604082 * 32^8 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 8 8 result ≤ 7940904227216025418 * 64^8 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun8B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 1) result := by
  refine layerLe (q:=8) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
#print axioms below
end WidthRun8B10
namespace WidthRun8B9
def schedule := slot WidthRun8B10.schedule 9 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 2) result := by
  refine layerLe (q:=8) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B10.schedule) (by decide) WidthRun8B10.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B9.checked (by decide) (by decide) (fun _ => WidthRun8B10.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
#print axioms below
end WidthRun8B9
namespace WidthRun8B8
def schedule := slot WidthRun8B9.schedule 8 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 3) result := by
  refine layerLe (q:=8) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B9.schedule) (by decide) WidthRun8B9.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B9.at8 (by decide) (by decide) (fun _ => WidthRun8B9.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
#print axioms below
end WidthRun8B8
namespace WidthRun8B7
def schedule := slot WidthRun8B8.schedule 7 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 4) result := by
  refine layerLe (q:=8) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B8.schedule) (by decide) WidthRun8B8.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.checked (by decide) (by decide) (fun _ => WidthRun8B8.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
#print axioms below
end WidthRun8B7
namespace WidthRun8B6
def schedule := slot WidthRun8B7.schedule 6 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 5) result := by
  refine layerLe (q:=8) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B7.schedule) (by decide) WidthRun8B7.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at6 (by decide) (by decide) (fun _ => WidthRun8B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
#print axioms below
end WidthRun8B6
namespace WidthRun8B5
def schedule := slot WidthRun8B6.schedule 5 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 6) result := by
  refine layerLe (q:=8) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B6.schedule) (by decide) WidthRun8B6.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at5 (by decide) (by decide) (fun _ => WidthRun8B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  exact cut part2 _ (by omega) (by omega)
#print axioms below
end WidthRun8B5
namespace WidthRun8B4
def schedule := slot WidthRun8B5.schedule 4 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 7) result := by
  refine layerLe (q:=8) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B5.schedule) (by decide) WidthRun8B5.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at4 (by decide) (by decide) (fun _ => WidthRun8B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
#print axioms below
end WidthRun8B4
namespace WidthRun8B3
def schedule := slot WidthRun8B4.schedule 3 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 8) result := by
  refine layerLe (q:=8) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B4.schedule) (by decide) WidthRun8B4.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at3 (by decide) (by decide) (fun _ => WidthRun8B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
#print axioms below
end WidthRun8B3
namespace WidthRun8B2
def schedule := slot WidthRun8B3.schedule 2 offers
theorem bounded : Bounded result 8 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 8 8 9) result := by
  refine layerLe (q:=8) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun8B3.schedule) (by decide) WidthRun8B3.below
    (trimLe (q:=8) (D:=8) (B:=source) Profile17B7.at2 (by decide) (by decide) (fun _ => WidthRun8B3.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
#print axioms below
end WidthRun8B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun8B2
theorem replay8 : ReplayBound 8 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun8B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun8B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun8B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay8
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
