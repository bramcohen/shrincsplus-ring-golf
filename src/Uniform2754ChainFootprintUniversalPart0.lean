import Uniform2754ChainFootprintUniversal

/-! Each degree has one certificate covering all four flag pairs and the
    correction used at the last date of a block. Use one kernel check per
    degree so its temporary arithmetic can be reclaimed before the next. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Universal.Late
open Sparse
set_option maxHeartbeats 600000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def width (d : ℕ) := 440 + 5*d
def generate (d : ℕ) := build 28 16 8 d (width d)
abbrev Record (d : ℕ) := {x : Line // Check 28 16 8 d (width d) x}

def row0 : Record 0 := ⟨eval% generate 0, by decide +kernel⟩
#print axioms row0
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Universal.Late
