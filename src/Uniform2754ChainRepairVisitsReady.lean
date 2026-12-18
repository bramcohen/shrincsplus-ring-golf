import Uniform2754ChainRepairVisitSeries
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
theorem visits0 : testRange testVisit 0=true := by decide +kernel
theorem visits1 : testRange testVisit 1=true := by decide +kernel
theorem visits2 : testRange testVisit 2=true := by decide +kernel
theorem visits3 : testRange testVisit 3=true := by decide +kernel
theorem visits4 : testRange testVisit 4=true := by decide +kernel
theorem visits5 : testRange testVisit 5=true := by decide +kernel
theorem visits6 : testRange testVisit 6=true := by decide +kernel
theorem visits7 : testRange testVisit 7=true := by decide +kernel
theorem visits8 : testRange testVisit 8=true := by decide +kernel
theorem visits9 : testRange testVisit 9=true := by decide +kernel
theorem visits10 : testRange testVisit 10=true := by decide +kernel
theorem visits11 : testRange testVisit 11=true := by decide +kernel
theorem visits12 : testRange testVisit 12=true := by decide +kernel
theorem visits13 : testRange testVisit 13=true := by decide +kernel
theorem visits14 : testRange testVisit 14=true := by decide +kernel
theorem visits15 : testRange testVisit 15=true := by decide +kernel
theorem visits16 : testRange testVisit 16=true := by decide +kernel

theorem allVisit {k d : Nat} (h : k+d ≤ 17) :
    VerifyGrid none k d (2^144) (field (2^144) (stored none k d)) := by
  apply visitCheck
  apply testOK
  generalize k+d=a at *
  interval_cases a
  · exact visits0
  · exact visits1
  · exact visits2
  · exact visits3
  · exact visits4
  · exact visits5
  · exact visits6
  · exact visits7
  · exact visits8
  · exact visits9
  · exact visits10
  · exact visits11
  · exact visits12
  · exact visits13
  · exact visits14
  · exact visits15
  · exact visits16
  · exact visits17
#print axioms allVisit
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data
