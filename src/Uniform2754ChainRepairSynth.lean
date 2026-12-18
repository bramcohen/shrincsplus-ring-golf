import Uniform2754ChainRepairGridBool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def eraseBit (g : Nat → Nat) (b m : Nat) :=
  if m &&& b = 0 then g m - g (m+b) else g m

def synth (x : Source) (k d : Nat) : Nat → Nat :=
  let f := fast x k d (2^144)
  eraseBit (eraseBit (eraseBit (eraseBit f 1) 2) 4) 8

def visit (k d : Nat) := synth none k d
def testVisit (k d : Nat) := scan none k d (2^144) (visit k d)

theorem visitCheck {k d : Nat} (e : testVisit k d = true) :
    VerifyGrid none k d (2^144) (field (2^144) (visit k d)) := audit _ _ _ _ _ e
theorem largest : testVisit 8 9 = true := by decide +kernel
#print axioms largest
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data
