import Uniform2754IncompletePrefixExactTable
import Uniform2754IncompleteTerminalRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

theorem gridZero (r : ℕ) (hr : 2 ≤ r) : labelPrice Terminal.grid r 0 = 0 := by
  have base : labelBase 0 = 0 := by
    apply NNRat.coe_injective
    change (2:ℚ)^0-1 = 0
    norm_num
  rw [labelPrice,base,zero_pow (by omega : r-1 ≠ 0)]
  have ub := RootGrid.upper (Terminal.tier r 0) (Terminal.tierPos r 0)
    (i:=0) (x:=0) (n:=r) (by omega) (by simp)
  have e : Terminal.grid.up r 0 = 0 :=
    le_antisymm (by rw [Nat.cast_zero,zero_div] at ub; exact ub) (by positivity)
  rw [e,NNRat.cast_zero]

theorem requiredZero {v : Term t} {r : ℕ} (req : Required v r) (pos : 0 < r) :
    labelPrice Terminal.grid r 0 = 0 := by
  apply gridZero
  unfold Required at req
  split at req <;> omega

theorem levels (A : Row t) (roots : A.roots = Terminal.grid) {m c : ℕ}
    (price : (∃ b, (Forest.group q t L c b).Nonempty) →
      Layout.SideChoice m q L (Secondary.height t L) c (A.primary L c))
    (len : (A.forest L c).length = Secondary.height t L)
    (checks : ∀ i : Fin (A.forest L c).length, let v := (A.forest L c).get i
      ∀ r ≤ q, Required v r → markerBill Terminal.grid q t L c (i.val+1) r ≤ (v.marks r : ℚ)) :
    SideForest A q L c m := by
  refine ⟨price,fun i => i.val+1,?_,?_⟩
  · intro b lo hi _
    exact ⟨⟨b-1,by omega⟩,by simp [Nat.sub_add_cancel lo]⟩
  intro i v r bound req
  rw [roots]
  exact ⟨requiredZero req,checks i r bound req⟩

#print axioms levels
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
