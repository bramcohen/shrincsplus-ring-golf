import Uniform2754LateWeightedSound
import Mathlib.Tactic.IntervalCases
import Uniform2754LateWeightedChecks0
import Uniform2754LateWeightedChecks1
import Uniform2754LateWeightedChecks2
import Uniform2754LateWeightedChecks8

/-! Bank representatives cover all 44 dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

theorem date_0 : Date 0 :=
  date_of_test (t := 0) (close := costs0_4) checked0 moments0_ok costs0_0_ok
    (by intro e; omega) checkedDate0

theorem date_1 : Date 1 :=
  date_of_test (t := 1) (close := costs0_4) checked0 moments0_ok costs0_1_ok
    (by intro e; omega) checkedDate1

theorem date_2 : Date 2 :=
  date_of_test (t := 2) (close := costs0_4) checked0 moments0_ok costs0_2_ok
    (by intro e; omega) checkedDate2

theorem date_3 : Date 3 :=
  date_of_test (t := 3) (close := costs0_4) checked0 moments0_ok costs0_3_ok
    (fun _ => costs0_4_ok) checkedDate3

theorem date_4 : Date 4 :=
  date_of_test (t := 4) (close := costs1_4) checked1 moments1_ok costs1_0_ok
    (by intro e; omega) checkedDate4

theorem date_5 : Date 5 :=
  date_of_test (t := 5) (close := costs1_4) checked1 moments1_ok costs1_1_ok
    (by intro e; omega) checkedDate5

theorem date_6 : Date 6 :=
  date_of_test (t := 6) (close := costs1_4) checked1 moments1_ok costs1_2_ok
    (by intro e; omega) checkedDate6

theorem date_7 : Date 7 :=
  date_of_test (t := 7) (close := costs1_4) checked1 moments1_ok costs1_3_ok
    (fun _ => costs1_4_ok) checkedDate7

theorem date_8 : Date 8 :=
  date_of_test (t := 8) (close := costs2_4) checked2 moments2_ok costs2_0_ok
    (by intro e; omega) checkedDate8

theorem date_9 : Date 9 :=
  date_of_test (t := 9) (close := costs2_4) checked2 moments2_ok costs2_1_ok
    (by intro e; omega) checkedDate9

theorem date_10 : Date 10 :=
  date_of_test (t := 10) (close := costs2_4) checked2 moments2_ok costs2_2_ok
    (by intro e; omega) checkedDate10

theorem date_11 : Date 11 :=
  date_of_test (t := 11) (close := costs2_4) checked2 moments2_ok costs2_3_ok
    (fun _ => costs2_4_ok) checkedDate11

theorem date_32 : Date 32 :=
  date_of_test (t := 32) (close := costs8_4) checked8 moments8_ok costs8_0_ok
    (by intro e; omega) checkedDate32

theorem date_33 : Date 33 :=
  date_of_test (t := 33) (close := costs8_4) checked8 moments8_ok costs8_1_ok
    (by intro e; omega) checkedDate33

theorem date_34 : Date 34 :=
  date_of_test (t := 34) (close := costs8_4) checked8 moments8_ok costs8_2_ok
    (by intro e; omega) checkedDate34

theorem date_35 : Date 35 :=
  date_of_test (t := 35) (close := costs8_4) checked8 moments8_ok costs8_3_ok
    (fun _ => costs8_4_ok) checkedDate35

theorem rank_certificate : Certificate := by
  intro t ht
  change Date t
  interval_cases t
  · exact date_0
  · exact date_1
  · exact date_2
  · exact date_3
  · exact date_4
  · exact date_5
  · exact date_6
  · exact date_7
  · exact date_8
  · exact date_9
  · exact date_10
  · exact date_11
  · exact date_transfer (t := 8) ⟨rfl,rfl,rfl,rfl⟩ rfl date_8
  · exact date_transfer (t := 9) ⟨rfl,rfl,rfl,rfl⟩ rfl date_9
  · exact date_transfer (t := 10) ⟨rfl,rfl,rfl,rfl⟩ rfl date_10
  · exact date_transfer (t := 11) ⟨rfl,rfl,rfl,rfl⟩ rfl date_11
  · exact date_transfer (t := 8) ⟨rfl,rfl,rfl,rfl⟩ rfl date_8
  · exact date_transfer (t := 9) ⟨rfl,rfl,rfl,rfl⟩ rfl date_9
  · exact date_transfer (t := 10) ⟨rfl,rfl,rfl,rfl⟩ rfl date_10
  · exact date_transfer (t := 11) ⟨rfl,rfl,rfl,rfl⟩ rfl date_11
  · exact date_transfer (t := 8) ⟨rfl,rfl,rfl,rfl⟩ rfl date_8
  · exact date_transfer (t := 9) ⟨rfl,rfl,rfl,rfl⟩ rfl date_9
  · exact date_transfer (t := 10) ⟨rfl,rfl,rfl,rfl⟩ rfl date_10
  · exact date_transfer (t := 11) ⟨rfl,rfl,rfl,rfl⟩ rfl date_11
  · exact date_transfer (t := 8) ⟨rfl,rfl,rfl,rfl⟩ rfl date_8
  · exact date_transfer (t := 9) ⟨rfl,rfl,rfl,rfl⟩ rfl date_9
  · exact date_transfer (t := 10) ⟨rfl,rfl,rfl,rfl⟩ rfl date_10
  · exact date_transfer (t := 11) ⟨rfl,rfl,rfl,rfl⟩ rfl date_11
  · exact date_transfer (t := 8) ⟨rfl,rfl,rfl,rfl⟩ rfl date_8
  · exact date_transfer (t := 9) ⟨rfl,rfl,rfl,rfl⟩ rfl date_9
  · exact date_transfer (t := 10) ⟨rfl,rfl,rfl,rfl⟩ rfl date_10
  · exact date_transfer (t := 11) ⟨rfl,rfl,rfl,rfl⟩ rfl date_11
  · exact date_32
  · exact date_33
  · exact date_34
  · exact date_35
  · exact date_transfer (t := 32) ⟨rfl,rfl,rfl,rfl⟩ rfl date_32
  · exact date_transfer (t := 33) ⟨rfl,rfl,rfl,rfl⟩ rfl date_33
  · exact date_transfer (t := 34) ⟨rfl,rfl,rfl,rfl⟩ rfl date_34
  · exact date_transfer (t := 35) ⟨rfl,rfl,rfl,rfl⟩ rfl date_35
  · exact date_transfer (t := 32) ⟨rfl,rfl,rfl,rfl⟩ rfl date_32
  · exact date_transfer (t := 33) ⟨rfl,rfl,rfl,rfl⟩ rfl date_33
  · exact date_transfer (t := 34) ⟨rfl,rfl,rfl,rfl⟩ rfl date_34
  · exact date_transfer (t := 35) ⟨rfl,rfl,rfl,rfl⟩ rfl date_35

#print axioms rank_certificate
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
