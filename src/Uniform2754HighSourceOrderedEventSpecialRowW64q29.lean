import Uniform2754HighSourceOrderedEventSpecialAsmWq29
import Uniform2754HighSourceOrderedEventSpecialRowsG
import Uniform2754HighSourceOrderedEventSpecialMono
/-!
Special side, row u = 64, q = 29, z = false (amine): the connected special histories weigh at most `2/13`, from the shared table Wq29.
Built and axiom-checked (standard axioms only).  No `sorry`.  Checks by kernel decision: the constants of the row are below those of the table
(`specPP`, `specAN`, `specBN` at scale 2^32 and 2^3000), the positivity of `FlN`, `klN`, and the product `13 * prod GF <= 15 * (D^4)^46`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem rowpos_W64q29 :
    ∀ t, t < 46 → 0 < FlN (2 ^ 3000) (rowWl (2 ^ 3000) 64 29 false) t ∧ 0 < klN (2 ^ 3000) (rowWl (2 ^ 3000) 64 29 false) t := by
  decide +kernel

theorem rowle_W64q29 :
    (∀ t, t ≤ 45 → specAN (2 ^ 32) (2 ^ 3000) 64 29 false t ≤ aFWq29 t) ∧
    (∀ t, t ≤ 45 → specBN (2 ^ 32) (2 ^ 3000) 64 29 false t ≤ bFWq29 t) ∧
    (∀ t, t ≤ 45 → specPP (2 ^ 32) 64 29 false t ≤ ppFWq29 t) := by
  decide +kernel

theorem rowprod_W64q29 :
    13 * (∏ s ∈ Finset.range 46, GFWq29 s) ≤ 15 * ((2 ^ 32) ^ 4) ^ 46 := by
  decide +kernel

theorem special_W64q29 (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a) (n : ℕ) (hn : n ≤ 46) :
    ∑ c ∈ (((Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c)).filter
        (fun c => SpecH roots 0 n ∅ c)),
      HW (29 : ℚ) (rowR 64 false) (Frow (fun t => (29 : ℚ) * rowR 64 false t)) roots
        (fun s => max ((Frow (fun t => (29 : ℚ) * rowR 64 false t) s)⁻¹ - 1) 0)
        (fun s => max (((29 : ℚ) * rowR 64 false s + Frow (fun t => (29 : ℚ) * rowR 64 false t) (s + 1))⁻¹ - 1) 0)
        n 0 ∅ c ≤ 2 / 13 :=
  special_row_leG (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 64) (q := 29) (z := false) (tab := tabWq29) (GamN := GFWq29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) path bit hp roots hr0 hrr hcc (rowpos_W64q29)
    (tabOK_mono (tabOK_Wq29) (rowle_W64q29).1 (rowle_W64q29).2.1 (rowle_W64q29).2.2) (rowprod_W64q29) n hn

#print axioms special_W64q29
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
