import Uniform2754SmallMasks
import Uniform2754ChainActiveBounds
namespace Uniform2754.Small.Digits
open Finset ChainActive Short2755.Primary.RootGame.Alias29
open Reentry Reentry.Paired.ChainHistory Reentry.ChainBins.Spill
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

variable {H : Type} [Fintype H] [DecidableEq H] {s : H → Kind} {P : Finset H}
  {u b k t r : ℕ} {M : Matrix}

theorem plain (hn : centers s P = k) (hm : P.card = k+t) (hs : P.card ≤ 8)
    (kinds : NaturalKinds (fun j : ↥P => s j.val))
    (sized : Sized (k+t) M) (pay : result u b k t 0 0 = (pack (k+t) M:ℤ)) :
    Checked (k+t) k (grid u b s P false false 0) M := by
  refine verified (existsOrdinary u b s P false false 0 hn hm hs) sized ?_
  rw [grid,ordinary]
  have c : Fintype.card ↥P = k+(t+0) := by simpa using hm
  exact (result_eq u b 0 kinds (A:=∅) (by simp) hn (card_empty) c).trans pay

theorem marked (hn : centers s P = k) (hm : P.card = k+(t+1)) (hs : P.card ≤ 8)
    (kinds : NaturalKinds (fun j : ↥P => s j.val)) (x : ↥P) (hx : s x.val ≠ .center)
    (sized : Sized (k+(t+1)) M) (pay : result u b k t 1 r = (pack (k+(t+1)) M:ℤ)) :
    Checked (k+(t+1)) k (roleGrid u b s P x (role r)) M := by
  refine verified (existsRole u b s P x r hn hm hs) sized ?_
  rw [roleGrid,special]
  have c : Fintype.card ↥P = k+(t+1) := by simpa using hm
  exact (result_eq u b r kinds (A:={x}) (by simpa) hn (card_singleton x) c).trans pay

#print axioms plain
#print axioms marked
end
end Uniform2754.Small.Digits
