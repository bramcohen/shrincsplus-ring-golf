import Uniform2754HighSourceOrderedEventOrdCapRowFinal
import Uniform2754HighSourceOrderedEventSpecialRowF16q29
import Uniform2754HighSourceOrderedEventSpecialAsmFq29
import Uniform2754HighSourceOrderedEventSpecialMono
import Uniform2754HighSourceOrderedEventOrdCapCgFq29
/-!
`GC <= 13/10` for the row u = 16, q = 29, z = true from the shared table Fq29, given the late restricted remainder `hwoL2` only (`LabelledBound2` is discharged) with the cap `Cg <= 21/20` and `hwoL2 : woLate2 <= 3/10 - 1/20` (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem row2cap_F16q29 (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a) (n : ℕ) (hn : n ≤ 46)
    (hwoL2 : woLate2 (29 : ℚ) (rowR 16 true) (Frow (fun t => (29 : ℚ) * rowR 16 true t)) roots
      (fun s => max ((Frow (fun t => (29 : ℚ) * rowR 16 true t) s)⁻¹ - 1) 0) (fun s => max (((29 : ℚ) * rowR 16 true s + Frow (fun t => (29 : ℚ) * rowR 16 true t) (s + 1))⁻¹ - 1) 0) n ≤ 3 / 10 - 1 / 20) :
    GC (29 : ℚ) (rowR 16 true) (Frow (fun t => (29 : ℚ) * rowR 16 true t)) roots
      (fun s => max ((Frow (fun t => (29 : ℚ) * rowR 16 true t) s)⁻¹ - 1) 0) (fun s => max (((29 : ℚ) * rowR 16 true s + Frow (fun t => (29 : ℚ) * rowR 16 true t) (s + 1))⁻¹ - 1) 0) n 0 ∅ ≤ 13 / 10 :=
  row_gc_le_final2_cap (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 16) (q := 29) (z := true) (tab := tabFq29) (GamN := GFFq29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) path bit hp roots hr0 hrr hcc (rowpos_F16q29)
    (tabOK_mono (tabOK_Fq29) (rowle_F16q29).1 (rowle_F16q29).2.1 (rowle_F16q29).2.2) n hn (Cg_le_cap_Fq29 hn) hwoL2

#print axioms row2cap_F16q29
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
