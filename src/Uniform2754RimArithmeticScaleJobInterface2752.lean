import Uniform2754RimArithmeticScaleJobsClosed2752
import Uniform2754RimArithmeticScaleFront

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool

set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

def earlyJobs : List Job := ScaleDirect.earlyJobs
theorem earlyJobs_eq : jobs bank9 bank7 (0,0) = earlyJobs :=
  (ScaleDirect.jobs_initial bank9 bank7 (0,0)).symm
theorem earlyJobs_length : earlyJobs.length = 456 := by decide +kernel

def literalJobs : List Job := ScaleDirect.literalJobs
theorem literalJobs_eq : jobs bank5 bank3 (0,0) = literalJobs :=
  (ScaleDirect.jobs_initial bank5 bank3 (0,0)).symm
theorem literalJobs_length : literalJobs.length = 456 := by decide +kernel

def jobs01 : List Job := ScaleDirect.jobs01
theorem jobs01_eq : jobs bank5 bank3 (0, 1) = jobs01 :=
  (ScaleDirect.jobs_initial bank5 bank3 (0, 1)).symm
theorem jobs01_length : jobs01.length = 656 := by decide +kernel

def jobs02 : List Job := ScaleDirect.jobs02
theorem jobs02_eq : jobs bank5 bank3 (0, 2) = jobs02 :=
  (ScaleDirect.jobs_initial bank5 bank3 (0, 2)).symm
theorem jobs02_length : jobs02.length = 672 := by decide +kernel

def jobs03 : List Job := ScaleDirect.jobs03
theorem jobs03_eq : jobs bank5 bank3 (0, 3) = jobs03 :=
  (ScaleDirect.jobs_initial bank5 bank3 (0, 3)).symm
theorem jobs03_length : jobs03.length = 684 := by decide +kernel

def jobs11 : List Job := ScaleDirect.jobs11
theorem jobs11_eq : jobs bank5 bank3 (1, 1) = jobs11 :=
  (ScaleDirect.jobs_initial bank5 bank3 (1, 1)).symm
theorem jobs11_length : jobs11.length = 456 := by decide +kernel

def jobs12 : List Job := ScaleDirect.jobs12
theorem jobs12_eq : jobs bank5 bank3 (1, 2) = jobs12 :=
  (ScaleDirect.jobs_initial bank5 bank3 (1, 2)).symm
theorem jobs12_length : jobs12.length = 572 := by decide +kernel

def jobs13 : List Job := ScaleDirect.jobs13
theorem jobs13_eq : jobs bank5 bank3 (1, 3) = jobs13 :=
  (ScaleDirect.jobs_initial bank5 bank3 (1, 3)).symm
theorem jobs13_length : jobs13.length = 634 := by decide +kernel

def jobs23 : List Job := ScaleDirect.jobs23
theorem jobs23_eq : jobs bank5 bank3 (2, 3) = jobs23 :=
  (ScaleDirect.jobs_initial bank5 bank3 (2, 3)).symm
theorem jobs23_length : jobs23.length = 586 := by decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
