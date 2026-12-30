import Uniform2754RimArithmeticScaleJobsClosed2752
import Uniform2754RimArithmeticScaleEarlyBank
import Uniform2754RimArithmeticScaleStreamBank
import Uniform2754RimArithmeticScaleReducedJobs01
import Uniform2754RimArithmeticScaleReducedJobs02
import Uniform2754RimArithmeticScaleReducedJobs03
import Uniform2754RimArithmeticScaleAdaptiveJobs11
import Uniform2754RimArithmeticScaleAdaptiveJobs12
import Uniform2754RimArithmeticScaleAdaptiveJobs13
import Uniform2754RimArithmeticScaleAdaptiveJobs23

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool.ScaleDirect

theorem bank9_agrees : bank9 = Pool.bank9 :=
  (unique_bank Pool.bank9).symm
#print axioms bank9_agrees

theorem bank7_agrees : bank7 = Pool.bank7 :=
  (unique_bank Pool.bank7).symm
#print axioms bank7_agrees

theorem bank5_agrees : bank5 = Pool.bank5 :=
  (unique_bank Pool.bank5).symm
#print axioms bank5_agrees

theorem bank3_agrees : bank3 = Pool.bank3 :=
  (unique_bank Pool.bank3).symm
#print axioms bank3_agrees

theorem earlyJobs_agrees : earlyJobs = Pool.earlyJobs :=
  (jobs_initial Pool.bank9 Pool.bank7 (0,0)).trans Pool.earlyJobs_eq
#print axioms earlyJobs_agrees

theorem earlyJobs_length : earlyJobs.length = 456 :=
  (congrArg List.length earlyJobs_agrees).trans Pool.earlyJobs_length
#print axioms earlyJobs_length

theorem literalJobs_agrees : literalJobs = Pool.literalJobs :=
  (jobs_initial Pool.bank5 Pool.bank3 (0,0)).trans Pool.literalJobs_eq
#print axioms literalJobs_agrees

theorem literalJobs_length : literalJobs.length = 456 :=
  (congrArg List.length literalJobs_agrees).trans Pool.literalJobs_length
#print axioms literalJobs_length

theorem jobs01_agrees : jobs01 = Pool.jobs01 :=
  (jobs_initial Pool.bank5 Pool.bank3 (0, 1)).trans Pool.jobs01_eq
#print axioms jobs01_agrees

theorem jobs01_length : jobs01.length = 656 :=
  (congrArg List.length jobs01_agrees).trans Pool.jobs01_length
#print axioms jobs01_length

theorem jobs02_agrees : jobs02 = Pool.jobs02 :=
  (jobs_initial Pool.bank5 Pool.bank3 (0, 2)).trans Pool.jobs02_eq
#print axioms jobs02_agrees

theorem jobs02_length : jobs02.length = 672 :=
  (congrArg List.length jobs02_agrees).trans Pool.jobs02_length
#print axioms jobs02_length

theorem jobs03_agrees : jobs03 = Pool.jobs03 :=
  (jobs_initial Pool.bank5 Pool.bank3 (0, 3)).trans Pool.jobs03_eq
#print axioms jobs03_agrees

theorem jobs03_length : jobs03.length = 684 :=
  (congrArg List.length jobs03_agrees).trans Pool.jobs03_length
#print axioms jobs03_length

theorem jobs11_agrees : jobs11 = Pool.jobs11 :=
  (jobs_initial Pool.bank5 Pool.bank3 (1, 1)).trans Pool.jobs11_eq
#print axioms jobs11_agrees

theorem jobs11_length : jobs11.length = 456 :=
  (congrArg List.length jobs11_agrees).trans Pool.jobs11_length
#print axioms jobs11_length

theorem jobs12_agrees : jobs12 = Pool.jobs12 :=
  (jobs_initial Pool.bank5 Pool.bank3 (1, 2)).trans Pool.jobs12_eq
#print axioms jobs12_agrees

theorem jobs12_length : jobs12.length = 572 :=
  (congrArg List.length jobs12_agrees).trans Pool.jobs12_length
#print axioms jobs12_length

theorem jobs13_agrees : jobs13 = Pool.jobs13 :=
  (jobs_initial Pool.bank5 Pool.bank3 (1, 3)).trans Pool.jobs13_eq
#print axioms jobs13_agrees

theorem jobs13_length : jobs13.length = 634 :=
  (congrArg List.length jobs13_agrees).trans Pool.jobs13_length
#print axioms jobs13_length

theorem jobs23_agrees : jobs23 = Pool.jobs23 :=
  (jobs_initial Pool.bank5 Pool.bank3 (2, 3)).trans Pool.jobs23_eq
#print axioms jobs23_agrees

theorem jobs23_length : jobs23.length = 586 :=
  (congrArg List.length jobs23_agrees).trans Pool.jobs23_length
#print axioms jobs23_length

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool.ScaleDirect
