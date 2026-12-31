import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun24B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 24 8 result ≤ 4315418314356909939104235 * 16^24 := by decide +kernel
#print axioms at16
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at32 : opening 32 24 8 result ≤ 776158416644517194544321 * 32^24 := by decide +kernel
#print axioms at32
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at64 : opening 64 24 8 result ≤ 194119437159585036410342 * 64^24 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun24B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 1) result := by
  refine layerLe (q:=24) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  exact cut part2 _ (by omega) (by omega)
#print axioms below
end WidthRun24B10
namespace WidthRun24B9
def schedule := slot WidthRun24B10.schedule 9 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 2) result := by
  refine layerLe (q:=24) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B10.schedule) (by decide) WidthRun24B10.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B9.checked (by decide) (by decide) (fun _ => WidthRun24B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 5
  · exact cut part2 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
#print axioms below
end WidthRun24B9
namespace WidthRun24B8
def schedule := slot WidthRun24B9.schedule 8 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 3) result := by
  refine layerLe (q:=24) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B9.schedule) (by decide) WidthRun24B9.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B9.at8 (by decide) (by decide) (fun _ => WidthRun24B9.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end WidthRun24B8
namespace WidthRun24B7
def schedule := slot WidthRun24B8.schedule 7 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 4) result := by
  refine layerLe (q:=24) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B8.schedule) (by decide) WidthRun24B8.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.checked (by decide) (by decide) (fun _ => WidthRun24B8.bounded)) ?_ broadOK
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
end WidthRun24B7
namespace WidthRun24B6
def schedule := slot WidthRun24B7.schedule 6 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 5) result := by
  refine layerLe (q:=24) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B7.schedule) (by decide) WidthRun24B7.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at6 (by decide) (by decide) (fun _ => WidthRun24B7.bounded)) ?_ broadOK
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
end WidthRun24B6
namespace WidthRun24B5
def schedule := slot WidthRun24B6.schedule 5 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 6) result := by
  refine layerLe (q:=24) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B6.schedule) (by decide) WidthRun24B6.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at5 (by decide) (by decide) (fun _ => WidthRun24B6.bounded)) ?_ broadOK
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
end WidthRun24B5
namespace WidthRun24B4
def schedule := slot WidthRun24B5.schedule 4 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 7) result := by
  refine layerLe (q:=24) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B5.schedule) (by decide) WidthRun24B5.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at4 (by decide) (by decide) (fun _ => WidthRun24B5.bounded)) ?_ broadOK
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
end WidthRun24B4
namespace WidthRun24B3
def schedule := slot WidthRun24B4.schedule 3 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 8) result := by
  refine layerLe (q:=24) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B4.schedule) (by decide) WidthRun24B4.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at3 (by decide) (by decide) (fun _ => WidthRun24B4.bounded)) ?_ broadOK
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
end WidthRun24B3
namespace WidthRun24B2
def schedule := slot WidthRun24B3.schedule 2 offers
theorem bounded : Bounded result 24 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 24 8 9) result := by
  refine layerLe (q:=24) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=WidthRun24B3.schedule) (by decide) WidthRun24B3.below
    (trimLe (q:=24) (D:=8) (B:=source) Profile28B7.at2 (by decide) (by decide) (fun _ => WidthRun24B3.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
#print axioms below
end WidthRun24B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun24B2
theorem replay24 : ReplayBound 24 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun24B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun24B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun24B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
