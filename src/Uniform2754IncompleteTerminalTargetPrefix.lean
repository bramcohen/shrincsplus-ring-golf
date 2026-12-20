import Uniform2754IncompleteTerminalLedgerBuild
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {bs : List Bool} {j : ℕ}

theorem prefixDirection (bs t : List Bool) (i : ℕ) (h : i < bs.length) :
    direction (origin (bs ++ t)) i = direction (origin bs) i := by
  simp only [direction,origin,List.getElem?_append_left h]

theorem prefixWalk (bs t : List Bool) (i : ℕ) (h : i ≤ bs.length) :
    walk (origin (bs ++ t)) i = walk (origin bs) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,walk,ih (by omega),prefixDirection _ _ _ (by omega)]

theorem prefixMarker (len : bs.length = 44-B) (lj : B ≤ j) (hj : j < 44)
    (t : List Bool) (d : ℕ) (y : ℤ) :
    markerMenu B (bs ++ t) j d y = markerMenu B bs j d y := by
  have turn : turnAt B (origin (bs ++ t)) j = turnAt B (origin bs) j :=
    prefixDirection _ _ (j-B) (by omega)
  have site : loc B (origin (bs ++ t)) j = loc B (origin bs) j :=
    prefixWalk _ _ (j-B) (by omega)
  have e : markerRole B (bs ++ t) j d y = markerRole B bs j d y := by
    funext bits
    simp only [markerRole,sibling,turn,site]
  rw [markerMenu,markerMenu,e]

theorem prefixLayouts (len : bs.length = 44-B) (lj : B ≤ j) (hj : j < 44)
    (t : List Bool) (m : ℕ) (s u : Finset (Fin n)) :
    layouts B (bs ++ t) j m s u = layouts B bs j m s u := by
  simp only [layouts,variants,prefixMarker len lj hj]

#print axioms prefixLayouts
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
