import Uniform2754OutsideTripleWindowOffer
import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OrdinaryHistoryProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function Tensor Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {k : Fin 3} {t n j : ℕ} {x y : Ticket}
theorem prior (h : retained k t x = retained k t y) {u : ℕ} (l : u ≤ t-10)
  (b : u ≤ 44) : (Event.path k x).site u = (Event.path k y).site u := by
 have init := congrArg Prod.fst h
 have d := congrArg (fun z => z.2.2.1) h
 induction u with
 | zero =>
   have e := congrArg Fin.val init
   exact Fin.ext e
 | succ u ih =>
   have f := congrFun d ⟨u,by omega⟩
   try dsimp only [retained] at f
   rw [if_pos (Or.inl (show u < t-10 by omega)),if_pos (Or.inl (show u < t-10 by omega))] at f
   have dir : (Event.path k x).dir u = (Event.path k y).dir u := f
   rw [Path.follows,Path.follows,ih (by omega) (by omega),dir]
theorem sameTag (h : retained k t x = retained k t y) (hi : t ≤ 23) :
  tag k x = tag k y := by
 have d := congrArg (fun z => z.2.2.1) h
 have endp : (Event.path k x).site (t+21) = (Event.path k y).site (t+21) :=
  congrArg (fun z => z.2.2.2) h
 have later (u : ℕ) (a : t+21 ≤ u) (b : u ≤ 44) :
   (Event.path k x).site u = (Event.path k y).site u := by
  induction u,a using Nat.le_induction with
  | base => exact endp
  | succ u hu ih =>
    have f := congrFun d ⟨u,by omega⟩
    try dsimp only [retained] at f
    rw [if_pos (Or.inr hu),if_pos (Or.inr hu)] at f
    have dir : (Event.path k x).dir u = (Event.path k y).dir u := f
    rw [Path.follows,Path.follows,ih (by omega),dir]
 exact Prod.ext (later 44 (by omega) le_rfl) (congrArg (fun z => z.2.1.2.1) h)
theorem indNN (P : Prop) : 0 ≤ Masks.ind P := ite_nonneg zero_le_one le_rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
