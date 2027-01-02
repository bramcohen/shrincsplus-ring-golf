import Uniform2754RimArithmeticScaleBanksClosed2752
import Uniform2754RimArithmeticStream

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool.ScaleDirect

theorem jobs_initial {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut) :
    jobs (initial H) (initial (H-2)) u = jobs B K u := by
  rw [unique_bank B, unique_bank K]

def earlyJobs : List Job := jobs bank9 bank7 (0,0)
theorem earlyJobs_eq : jobs bank9 bank7 (0,0) = earlyJobs := rfl

def literalJobs : List Job := jobs bank5 bank3 (0,0)
theorem literalJobs_eq : jobs bank5 bank3 (0,0) = literalJobs := rfl

def jobs01 : List Job := jobs bank5 bank3 (0, 1)
theorem jobs01_eq : jobs bank5 bank3 (0, 1) = jobs01 := rfl

def jobs02 : List Job := jobs bank5 bank3 (0, 2)
theorem jobs02_eq : jobs bank5 bank3 (0, 2) = jobs02 := rfl

def jobs03 : List Job := jobs bank5 bank3 (0, 3)
theorem jobs03_eq : jobs bank5 bank3 (0, 3) = jobs03 := rfl

def jobs11 : List Job := jobs bank5 bank3 (1, 1)
theorem jobs11_eq : jobs bank5 bank3 (1, 1) = jobs11 := rfl

def jobs12 : List Job := jobs bank5 bank3 (1, 2)
theorem jobs12_eq : jobs bank5 bank3 (1, 2) = jobs12 := rfl

def jobs13 : List Job := jobs bank5 bank3 (1, 3)
theorem jobs13_eq : jobs bank5 bank3 (1, 3) = jobs13 := rfl

def jobs23 : List Job := jobs bank5 bank3 (2, 3)
theorem jobs23_eq : jobs bank5 bank3 (2, 3) = jobs23 := rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool.ScaleDirect
