import Uniform2754Bridge
import Uniform2754U4
import Uniform2754U5
import Uniform2754U6

/- Independent list bounds including the shortage bill at the full search cap. -/
namespace Uniform2754.Owner
open Finset BigOperators ShrincsGolfCandidate.Match Alias29.SearchCost
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 100000
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) =
        ((2^24 / 131 * 3175861515109864899717998550155069 : ℕ) : ℝ) / Tt)

def branch (b n : ℕ) (s : Shp) := Shp.join b n s s

def shape4 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 8 1183 (ownerShape 4))))
theorem owners4 : ownerRow 4 = U4.owners := by decide +kernel
include hx bal in
theorem price4 :
    Weighted.offered π res ftsWeight acc z shape4 6 +
      Shortage.bill (2^4) * z^(722181+56890) ≤ (11938438556:ℝ)/10^10 * z^31179 := by
  have h0 := bal 0 (by decide)
  have a4 := start (π:=π) (res:=res) owners4
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a3 := nextLevel (b:=8) (C:=616) rfl (by decide) a4 (bal 8 (by decide)) U4.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U4.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U4.lev1
  exact finish (i:=4) (hard:=56890) (n:=31179) U4.root rfl (by decide) a1
    (bal 7 (by decide)) hx (by decide) (by decide) (by decide) U4.fee
#print axioms price4

def shape5 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 4 1183 (branch 8 162 (ownerShape 5)))))
theorem owners5 : ownerRow 5 = U5.owners := by decide +kernel
include hx bal in
theorem price5 :
    Weighted.offered π res ftsWeight acc z shape5 7 +
      Shortage.bill (2^5) * z^(722181+63258) ≤ (11938438556:ℝ)/10^10 * z^34655 := by
  have h0 := bal 0 (by decide)
  have a5 := start (π:=π) (res:=res) owners5
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a4 := nextLevel (b:=8) (C:=274) rfl (by decide) a5 (bal 8 (by decide)) U5.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) U5.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U5.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U5.lev1
  exact finish (i:=5) (hard:=63258) (n:=34655) U5.root rfl (by decide) a1
    (bal 7 (by decide)) hx (by decide) (by decide) (by decide) U5.fee
#print axioms price5

def shape6 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 4 1183 (branch 4 162 (branch 8 77 (ownerShape 6))))))
theorem owners6 : ownerRow 6 = U6.owners := by decide +kernel
include hx bal in
theorem price6 :
    Weighted.offered π res ftsWeight acc z shape6 8 +
      Shortage.bill (2^6) * z^(722181+82234) ≤ (11938438556:ℝ)/10^10 * z^45515 := by
  have h0 := bal 0 (by decide)
  have a6 := start (π:=π) (res:=res) owners6
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a5 := nextLevel (b:=8) (C:=211) rfl (by decide) a6 (bal 8 (by decide)) U6.lev5
  have a4 := nextLevel (b:=4) (C:=77) rfl (by decide) a5 (bal 4 (by decide)) U6.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) U6.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U6.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U6.lev1
  exact finish (i:=6) (hard:=82234) (n:=45515) U6.root rfl (by decide) a1
    (bal 7 (by decide)) hx (by decide) (by decide) (by decide) U6.fee
#print axioms price6
end
end Uniform2754.Owner
