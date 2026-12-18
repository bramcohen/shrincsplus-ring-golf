import Uniform2754OutsideTripleWindowRate
import Uniform2754OutsideTripleTierRates
import Uniform2754OutsideTripleExceptionDense
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open Repair

/-- All non-direction coordinates, the owner, past and future direction
bits and the site at which the retained suffix begins. -/
def retained (k : Fin 3) (t : ℕ) (x : Ticket) :=
  ((draw k x).1.1,(draw k x).2,
   (fun i : Fin 44 => if i.val < t-10 ∨ t+21 ≤ i.val then (draw k x).1.2 i else false),
   (Event.path k x).site (t+21))

variable {k : Fin 3} {t s n : ℕ} {r x y : Ticket} {e : Token}

theorem keep (h : same k s x y) (lo : t-10 ≤ s) (hi : s+22 ≤ t+21) (endp : t+21 ≤ 44) :
    retained k t x = retained k t y := by
  have finish (u : ℕ) (hu : s+22 ≤ u) (u44 : u ≤ 44) :
      (Event.path k x).site u = (Event.path k y).site u := by
    induction u, hu using Nat.le_induction with
    | base => exact h.2
    | succ u hu ih =>
      have b : (Event.path k x).dir u = (Event.path k y).dir u :=
        h.1.2.2 ⟨u,by omega⟩ (Or.inr hu)
      rw [Path.follows,Path.follows,ih (by omega),b]
  refine Prod.ext h.1.1 (Prod.ext h.1.2.1 (Prod.ext ?_ (finish _ hi endp)))
  funext i
  dsimp only [retained]
  split
  · exact h.1.2.2 i (by omega)
  rfl

theorem away (early : 10 ≤ t) (late : t ≤ 23) (r : Ticket) (i : Fin n)
    {W : Bucket n → ℚ} (pos : ∀ a,0 ≤ W a) (hn : n ≤ 28)
    (invar : ∀ a : Bucket n, ∀ j, j ≠ i → ∀ x y, retained k t x = retained k t y →
      W (update a j x) = W (update a j y)) :
    ExceptRates k t r W i 30 := by
  refine exceptFlat i W (ρ:=1/2047) (by norm_num) ?_ ?_
  · have h : ((n-1:ℕ):ℚ) ≤ 27 := by exact_mod_cast (by omega : n-1 ≤ 27)
    linarith only [h]
  intro e he j ne
  have lim := ((mem_tokens _).mp he).1
  refine stable (s:=t-10+e.1) (by omega) (by omega) pos ?_
  intro a x y _ h
  exact (invar a j ne x y (keep h (by omega) (by omega) (by omega))).le

theorem separatedOffer (early : 10 ≤ t) (late : t ≤ 23) (r : Ticket) (i : Fin n)
    {W : Bucket n → ℚ} (pos : ∀ a,0 ≤ W a) (hn : n ≤ 28)
    (invar : ∀ a : Bucket n, ∀ j, j ≠ i → ∀ x y, retained k t x = retained k t y →
      W (update a j x) = W (update a j y)) :
    mass W (fun a => repair t k n a r ∧ Used (Event.tapes k a) (Event.path k r) (t+1) i) ≤
      1/64 * mass W (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) :=
  denseOffer pos (away early late r i pos hn invar) (by omega) hn

#print axioms separatedOffer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
