import Uniform2752LargeFirstReadSievePhysical
import Uniform2752InteriorBandMixItem

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

def shortCell (q r i h : ℕ) (k : BinKey) : ℕ :=
  (mxOf q r i (menuOf (capsOf q (FirstBooks.K q)) k)).getD (h-i) 0

def bestCell (i h l : ℕ) (P : List (ℕ × Tail)) : ℕ :=
  let n := CUT+1-min i CUT
  (if i = 0 then bestZero P l n else bestAt i P l n).getD (h-min i CUT) 0

def longCell (q r i h m e l : ℕ) : ℕ :=
  let P := profilesFor q r (capsOf q (FirstBooks.K q)) m e
  if P.isEmpty then 0 else bestCell i h l P

def columnPrices (q r col h i : ℕ) : Prices (min q 33) i where
  short k := if k.2.2.2.1 = col ∧ i ≤ 5 ∧ i ≤ h then
    (k.2.2.2.2 : ℚ) / 91 * ((shortCell q r i h k : ℚ) / SCALE / 26^i) else 0
  long k l := if k.2.2 = col ∧ min i CUT ≤ h ∧ l ≤ maxGap k.1 k.2.1 then
    (longCell q r i h k.1 k.2.1 l : ℚ) / SCALE / 26^i else 0
  short_nn := by intros; split <;> positivity
  long_nn := by intros; split <;> positivity
  stop := by
    intro k _ l past
    exact if_neg (fun hit => past.not_ge hit.2.2)

#print axioms columnPrices
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
