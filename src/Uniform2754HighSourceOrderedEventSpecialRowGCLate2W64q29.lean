import Uniform2754HighSourceOrderedEventOrdLate2
import Uniform2754HighSourceOrderedEventSpecialRowW64q29
import Uniform2754HighSourceOrderedEventSpecialAsmWq29
import Uniform2754HighSourceOrderedEventSpecialMono
import Uniform2754HighSourceOrderedEventSpecialCgWq29
/-!
`GC <= 13/10` for the row u = 64, q = 29, z = false from the shared table Wq29, given `hLab2` and the late restricted remainder `hwoL2` (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem row2late_W64q29 (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a) (n : ℕ) (hn : n ≤ 46)
    (hLab2 : LabelledBound2 (29 : ℚ) (rowR 64 false) (Frow (fun t => (29 : ℚ) * rowR 64 false t)) roots
      (fun s => max ((Frow (fun t => (29 : ℚ) * rowR 64 false t) s)⁻¹ - 1) 0) (fun s => max (((29 : ℚ) * rowR 64 false s + Frow (fun t => (29 : ℚ) * rowR 64 false t) (s + 1))⁻¹ - 1) 0) n)
    (hwoL2 : woLate2 (29 : ℚ) (rowR 64 false) (Frow (fun t => (29 : ℚ) * rowR 64 false t)) roots
      (fun s => max ((Frow (fun t => (29 : ℚ) * rowR 64 false t) s)⁻¹ - 1) 0) (fun s => max (((29 : ℚ) * rowR 64 false s + Frow (fun t => (29 : ℚ) * rowR 64 false t) (s + 1))⁻¹ - 1) 0) n ≤ 3 / 10 - 2 / 13) :
    GC (29 : ℚ) (rowR 64 false) (Frow (fun t => (29 : ℚ) * rowR 64 false t)) roots
      (fun s => max ((Frow (fun t => (29 : ℚ) * rowR 64 false t) s)⁻¹ - 1) 0) (fun s => max (((29 : ℚ) * rowR 64 false s + Frow (fun t => (29 : ℚ) * rowR 64 false t) (s + 1))⁻¹ - 1) 0) n 0 ∅ ≤ 13 / 10 :=
  row_gc_le_late2 (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 64) (q := 29) (z := false) (tab := tabWq29) (GamN := GFWq29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) path bit hp roots hr0 hrr hcc (rowpos_W64q29)
    (tabOK_mono (tabOK_Wq29) (rowle_W64q29).1 (rowle_W64q29).2.1 (rowle_W64q29).2.2) n hn (Cg_le_Wq29 hn) hLab2 hwoL2

#print axioms row2late_W64q29
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
