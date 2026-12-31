import Alias29ContactsRect
namespace Short2755.Primary.RootGame.Alias29.FastPairs
set_option maxRecDepth 50000
set_option maxHeartbeats 7500000

def smaller : Nat → Nat → Nat → Nat
  | a+1,b+1,c+1 => rect a b c
  | _,_,_ => 0

/-- Hit complement in a single direction and offset. -/
def cell (a b c index : Nat) :=
  if index=16 then 0 else
    smaller (if index.testBit 0 then a else 12)
      (if index.testBit 1 then b else if index.testBit 3 && c=0 then 13 else 14)
      (if index.testBit 2 then c else 23)

def formula (f : Nat → Nat → Int) (q : Nat → Nat) : Int :=
    (4 : Int) * f (4 * q 0) (24 * q 0) +
    (-4 : Int) * f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) +
    (-4 : Int) * f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) +
    (4 : Int) * f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
    (-8 : Int) * f (2 * q 1) (16 * q 0 + 2 * q 1) +
    (2 : Int) * f (1 * q 3) (14 * q 0 + 2 * q 1 + 1 * q 2) +
    (6 : Int) * f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) +
    (-2 : Int) * f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
    (6 : Int) * f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) +
    (-4 : Int) * f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
    (4 : Int) * f (2 * q 1) (12 * q 0 + 2 * q 1) +
    (-2 : Int) * f (1 * q 3) (10 * q 0 + 2 * q 1 + 1 * q 2) +
    (-2 : Int) * f (1 * q 5 + 1 * q 9) (6 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) +
    (2 : Int) * f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
    (2 : Int) * f (1 * q 5 + 1 * q 9) (14 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) +
    (-2 : Int) * f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) +
    (-2 : Int) * f (1 * q 3) (6 * q 0 + 2 * q 1 + 3 * q 2) +
    (-2 : Int) * f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) +
    (2 : Int) * f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6)

def evaluate (f : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => (multiplicity i : Int) * formula f (cell (aa i) (bb i) (cc i)) + evaluate f i

def mono (k r : Nat) (a b : Nat) : Int := ((a^k * b^r : Nat) : Int)
def totalPower (n : Nat) (a b : Nat) : Int := (((a+b)^n : Nat) : Int)
theorem mix0 : evaluate (totalPower 0) 165 = 0 := by decide +kernel
theorem mix1 : evaluate (totalPower 1) 165 = 2320 := by decide +kernel
theorem mix2 : evaluate (totalPower 2) 165 = 398525632 := by decide +kernel
theorem mix3 : evaluate (totalPower 3) 165 = 13860051953680 := by decide +kernel
theorem first00 : evaluate (mono 0 0) 165 = 0 := by decide +kernel
theorem first01 : evaluate (mono 0 1) 165 = 0 := by decide +kernel
theorem first02 : evaluate (mono 0 2) 165 = 37114784 := by decide +kernel
theorem first03 : evaluate (mono 0 3) 165 = 4209666811824 := by decide +kernel
theorem first10 : evaluate (mono 1 0) 165 = 2320 := by decide +kernel
theorem first11 : evaluate (mono 1 1) 165 = 141335108 := by decide +kernel
theorem first12 : evaluate (mono 1 2) 165 = 2333184107268 := by decide +kernel
theorem first13 : evaluate (mono 1 3) 165 = 25941706890394892 := by decide +kernel
theorem first20 : evaluate (mono 2 0) 165 = 78740632 := by decide +kernel
theorem first21 : evaluate (mono 2 1) 165 = 811814456340 := by decide +kernel
theorem first22 : evaluate (mono 2 2) 165 = 7106407847173684 := by decide +kernel
theorem first23 : evaluate (mono 2 3) 165 = 56495466057472337532 := by decide +kernel
theorem first30 : evaluate (mono 3 0) 165 = 215389451032 := by decide +kernel
theorem first31 : evaluate (mono 3 1) 165 = 1646009310146444 := by decide +kernel
theorem first32 : evaluate (mono 3 2) 165 = 12022966364305697052 := by decide +kernel
theorem first33 : evaluate (mono 3 3) 165 = 84847606515483360614420 := by decide +kernel
#print axioms first33
end Short2755.Primary.RootGame.Alias29.FastPairs

-- Paired timing sample of twenty modules.
