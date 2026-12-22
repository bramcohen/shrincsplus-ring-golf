import Uniform2754LightLiveHeadFit

/-! UNTESTED. Init-only. `autoTag u q lastBase lastValue base T K` is the recursive tag family of `liveFullFixed`: tag 0 is
`fitRow` of the last-stage value, and tag `m+1` is `middleRow` of stage `7-(m+1)` whose previous menu is `autoStock` built
from the previous tag, with the non-root `JointStrip.stock` formula
`fun g j => if j < 4 then base (6-b) g j else if g < 6 ∧ j < 68 then tag (6-b) (64*g+(j-4)) else 0`
(for stages `b = 6, 5, 4, 3` this reads tag `6-b = m`, the previous tag). `liveHead_auto` is `liveHead_fit` for `autoTag`
when the stock of the four middle stages is `autoStock`. No `sorry`. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightPriceDigits (Lanes liveLastTile liveTile denFixed radixFixed advanceFixed)
open Uniform2754.LightCountBill (Counts)

/-- The non-root stock of stage `b` read from the base menus and the tag rows. -/
def autoStock (base : Nat → Nat → Nat → Nat) (tag : Nat → Nat → Nat) (b : Nat) : Nat → Nat → Nat :=
  fun g j => if j < 4 then base (6-b) g j else if g < 6 ∧ j < 68 then tag (6-b) (64*g+(j-4)) else 0

/-- The computed tag rows: the last-stage row, then each middle stage from the previous tag. -/
def autoTag (u q : Nat) (lastBase : Nat → Nat → Nat)
    (lastValue : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (base : Nat → Nat → Nat → Nat) (T : Nat → Nat → Nat → Counts) (K : Nat → Nat → Bool → Lanes) :
    Nat → Nat → Nat
  | 0 => fitRow q (4000 * 2^144) lastBase lastValue
  | m+1 => middleRow (denFixed u (7-(m+1))) (16*radixFixed (7-(m+1))) q
      (1000 * advanceFixed u (7-(m+1)) q 1) (base (m+1))
      (autoStock base (autoTag u q lastBase lastValue base T K m) (7-(m+1)))
      (fun k x => T (7-(m+1)) k x) (fun k h => K (7-(m+1)) k h)

theorem autoTag_zero (u q : Nat) (lastBase : Nat → Nat → Nat)
    (lastValue : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (base : Nat → Nat → Nat → Nat) (T : Nat → Nat → Nat → Counts) (K : Nat → Nat → Bool → Lanes) :
    autoTag u q lastBase lastValue base T K 0 = fitRow q (4000 * 2^144) lastBase lastValue := rfl

theorem autoTag_succ (u q : Nat) (lastBase : Nat → Nat → Nat)
    (lastValue : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (base : Nat → Nat → Nat → Nat) (T : Nat → Nat → Nat → Counts) (K : Nat → Nat → Bool → Lanes) (m : Nat) :
    autoTag u q lastBase lastValue base T K (m+1) = middleRow (denFixed u (7-(m+1)))
      (16*radixFixed (7-(m+1))) q (1000 * advanceFixed u (7-(m+1)) q 1) (base (m+1))
      (autoStock base (autoTag u q lastBase lastValue base T K m) (7-(m+1)))
      (fun k x => T (7-(m+1)) k x) (fun k h => K (7-(m+1)) k h) := rfl

theorem liveHead_auto (u q k x : Nat) (hkx : k + x ≤ q)
    (lastBase : Nat → Nat → Nat)
    (lastValue : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (base stock : Nat → Nat → Nat → Nat) (T : Nat → Nat → Nat → Counts)
    (K : Nat → Nat → Bool → Lanes)
    (hs : ∀ m < 4, stock (7-(m+1)) =
      autoStock base (autoTag u q lastBase lastValue base T K m) (7-(m+1))) :
    liveLastTile q (4000 * 2^144) k x lastBase lastValue (autoTag u q lastBase lastValue base T K 0) = true ∧
    ((List.range 4).all fun m =>
      liveTile (denFixed u (7-(m+1))) (16*radixFixed (7-(m+1))) q (1000 * advanceFixed u (7-(m+1)) q 1) k x
        (base (m+1)) (stock (7-(m+1))) (T (7-(m+1)) k x) (K (7-(m+1)) k)
        (autoTag u q lastBase lastValue base T K (m+1))) = true :=
  liveHead_fit u q k x hkx lastBase lastValue base stock T K (autoTag u q lastBase lastValue base T K) rfl
    (fun m hm => by rw [hs m hm]; rfl)

#print axioms liveHead_auto
end Uniform2754.LightLiveFit
