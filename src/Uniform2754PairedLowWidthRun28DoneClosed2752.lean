import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OKClosed2752
import Uniform2754PairedLowProfile28B7OKClosed2752
import Uniform2754PairedLowWidthRun28B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 28 9 result ≤ 27781366232334212577332587 * 16^28 := by decide +kernel
#print axioms at16
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at32 : opening 32 28 9 result ≤ 4375535129671579929686071 * 32^28 := by decide +kernel
#print axioms at32
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at64 : opening 64 28 9 result ≤ 1067607806413527155889053 * 64^28 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun28B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 1) result := by
  refine layerLe (q:=28) (D:=9) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 6
  · exact cut part2 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end WidthRun28B10
namespace WidthRun28B9
def schedule := slot WidthRun28B10.schedule 9 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 2) result := by
  refine layerLe (q:=28) (D:=9) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B10.schedule) (by decide) WidthRun28B10.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B9.checked (by decide) (by decide) (fun _ => WidthRun28B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end WidthRun28B9
namespace WidthRun28B8
def schedule := slot WidthRun28B9.schedule 8 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 3) result := by
  refine layerLe (q:=28) (D:=9) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B9.schedule) (by decide) WidthRun28B9.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B9.at8 (by decide) (by decide) (fun _ => WidthRun28B9.bounded)) ?_ broadOK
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
#print axioms below
end WidthRun28B8
namespace WidthRun28B7
def schedule := slot WidthRun28B8.schedule 7 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 4) result := by
  refine layerLe (q:=28) (D:=9) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B8.schedule) (by decide) WidthRun28B8.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.checked (by decide) (by decide) (fun _ => WidthRun28B8.bounded)) ?_ broadOK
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
#print axioms below
end WidthRun28B7
namespace WidthRun28B6
def schedule := slot WidthRun28B7.schedule 6 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 5) result := by
  refine layerLe (q:=28) (D:=9) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B7.schedule) (by decide) WidthRun28B7.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at6 (by decide) (by decide) (fun _ => WidthRun28B7.bounded)) ?_ broadOK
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
#print axioms below
end WidthRun28B6
namespace WidthRun28B5
def schedule := slot WidthRun28B6.schedule 5 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 6) result := by
  refine layerLe (q:=28) (D:=9) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B6.schedule) (by decide) WidthRun28B6.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at5 (by decide) (by decide) (fun _ => WidthRun28B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 6
  · exact cut part5 _ (by omega) (by omega)
  by_cases h6 : i.val < 7
  · exact cut part6 _ (by omega) (by omega)
  by_cases h7 : i.val < 8
  · exact cut part7 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms below
end WidthRun28B5
namespace WidthRun28B4
def schedule := slot WidthRun28B5.schedule 4 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 7) result := by
  refine layerLe (q:=28) (D:=9) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B5.schedule) (by decide) WidthRun28B5.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at4 (by decide) (by decide) (fun _ => WidthRun28B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 6
  · exact cut part5 _ (by omega) (by omega)
  by_cases h6 : i.val < 7
  · exact cut part6 _ (by omega) (by omega)
  by_cases h7 : i.val < 8
  · exact cut part7 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms below
end WidthRun28B4
namespace WidthRun28B3
def schedule := slot WidthRun28B4.schedule 3 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 8) result := by
  refine layerLe (q:=28) (D:=9) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B4.schedule) (by decide) WidthRun28B4.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at3 (by decide) (by decide) (fun _ => WidthRun28B4.bounded)) ?_ broadOK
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
#print axioms below
end WidthRun28B3
namespace WidthRun28B2
def schedule := slot WidthRun28B3.schedule 2 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 9) result := by
  refine layerLe (q:=28) (D:=9) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun28B3.schedule) (by decide) WidthRun28B3.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at2 (by decide) (by decide) (fun _ => WidthRun28B3.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
#print axioms below
end WidthRun28B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow.WidthReplay
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
theorem replay28 : ReplayBound 28 := by
  refine ⟨9,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow.WidthReplay
