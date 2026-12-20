import Uniform2754HighSourceOrderedEventOrdBillFees
import Uniform2754HighSourceOrderedEventOrdPackFloor

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

open _root_.Alias29.FastRows

def Verified (a h p s m n t R word : Nat) : Prop :=
  ∃ labels L book counts : Nat, 0 < L ∧ Raw.defects a h p s labels L book = 0 ∧
    counts = Raw.census labels L (radix a) ∧
    Raw.compress a m n (64*((11+55*(m+n))/64+1)) counts book L t 1 < R ∧
    Raw.compress a m n (64*((11+55*(m+n))/64+1)) counts book L t R = word

def flag (p i d : Nat) := (Raw.marked i d || decide (p = d)).toNat

def tag (p i : Nat) := flag p i 0 + 2*flag p i 1 + 4*flag p i 2 + 8*flag p i 3

def here (q c : Nat) := if 16 ≤ c then q else c

def away (p q m c : Nat) :=
  if 16 ≤ c then 0 else if p = 4 then q - max c m else q-m-c

def Profile (a h p q m t R : Nat) (w : Nat → Nat → Nat) :=
  ∀ c, c < 17 → ∀ i, i < 16 →
    Verified a h (day p c) (tag (day p c) i) (here q c) (away p q m c) t R (w c i)

#print axioms Profile
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill
