import Uniform2754ChainGuardLast
import Uniform2754ChainGuardDyadic
import Uniform2754ChainHistoryGroupCounted
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

def withSeed (q : ℕ) (T : ℕ → ℕ → ℚ) (b k : ℕ) :=
  if b = 11 then terminal q k else T b k

theorem lastSeeded (T : ℕ → ℕ → ℚ) (hq : Fintype.card H ≤ 28) (g : H → Paired.Status) :
    tightPrice g false ≤ withSeed (Fintype.card H) T 11 (ChainBins.count g) *
      d^((cohort g .fresh).card + (cohort g .older).card) := seedLast hq g

def dyadicTable (s : H → Kind) (i : ℕ) : ℚ := (roundedRow s i:ℚ)/U

def withGuard (F : ℕ → Table H) (b : ℕ) : Table H :=
  if b = 11 then dyadicTable else F b

theorem positive (s : H → Kind) (i : ℕ) : 0 ≤ dyadicTable s i := by
  unfold dyadicTable; positivity

theorem symmetric : Group.Symm (dyadicTable (H:=H)) :=
  Group.countedSymm (H:=H) (fun a i => (dyadic (Fintype.card H) (a .center) (a .free)
    (a .older) (a .fresh) i : ℚ) / U)

theorem lastGuard (D : Support H) (F : ℕ → Table H) (g : H → Paired.Status)
    (hd : D 11 (fun j => kind 11 (g j))) (i : ℕ) (hi : i ≤ 65) :
    endCost (tightPrice g) (Fintype.card H) (ChainBins.count g) unitScale i / unitScale ≤
      withGuard F 11 (fun j => kind 11 (g j)) i :=
  memoDyadic (D:=D) (F:=withGuard F) (fun _ _ _ _ => le_rfl) g hd i hi

#print axioms lastGuard
#print axioms lastSeeded
end
end Uniform2754.ChainGuard
