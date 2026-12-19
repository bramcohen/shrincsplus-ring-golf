import Uniform2754HighSourceOrderedEventOrdCapCg
import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
`Cg` bound for the shared table Fq1 (amine): the compounded root factor of `GFFq1` over `n <= 46` dates is at most `21/20`.
Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem Cg_le_cap_Fq1 {n : ℕ} (hn : n ≤ 46) :
    Cg (fun s => (GFFq1 s : ℚ) / ((2 ^ 32 : ℕ) : ℚ) ^ 4) n 0 ≤ 21 / 20 :=
  Cg_le_of_prod_cap (by norm_num) (fun s => le_max_left _ _) (by decide +kernel) hn

#print axioms Cg_le_cap_Fq1
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
