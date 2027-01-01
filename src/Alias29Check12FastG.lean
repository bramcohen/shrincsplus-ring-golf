import Alias29Host
import Alias29CheckFast

/-!
# C3 fast replay for `q = 12` (`Alias29Check12FastG`)

Exports the exact same `V1..V10`, `C1..C10`, `B11`, `result`, `W32.{FH,GH,GK,result}`,
and `W64.{FH,GH,GK,result}` statements as `Alias29Check12G.lean` using `certifyBroadFast`,
`certifyFast`, and `finishTwoStagesFast_eq` from `Alias29CheckFast.lean`, with zero
`q*LLLLL` subtree pyramids and no new hypotheses.
-/
namespace Alias29.Integer.Alias29Check12Fast
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

def data : List Tree := suggestTables 16 12

def a0 := stopAt 12
theorem A0 : a0 = phase 16 12 0 := rfl
def b0 := fun k => uniform 16 12 0 k
theorem B0 : b0 = uniform 16 12 0 := rfl
def z0 := fetch data 0
theorem w0 : Tree.test b0 z0 = true := by decide +kernel
def v0 := Tree.read b0 z0
theorem V0 : v0 = uniform 16 12 0 := cached _ _ _ w0 B0

def z1 := fetch data 1
def v1 := Tree.read (fun k => broad 16 12 10 k (memo v0)) z1
theorem V1 : v1 = uniform 16 12 1 := certifyBroadFast 16 12 0 v0 z1 V0 (by decide +kernel)
def t1 := fetch data 2
def c1 := Tree.read (uncached 16 12 0 v0 a0) t1
theorem C1 : c1 = phase 16 12 1 := certifyFast 16 12 0 v0 a0 t1 V0 A0 (by decide +kernel)

def z2 := fetch data 3
def v2 := Tree.read (fun k => broad 16 12 9 k (memo v1)) z2
theorem V2 : v2 = uniform 16 12 2 := certifyBroadFast 16 12 1 v1 z2 V1 (by decide +kernel)
def t2 := fetch data 4
def c2 := Tree.read (uncached 16 12 1 v1 c1) t2
theorem C2 : c2 = phase 16 12 2 := certifyFast 16 12 1 v1 c1 t2 V1 C1 (by decide +kernel)

def z3 := fetch data 5
def v3 := Tree.read (fun k => broad 16 12 8 k (memo v2)) z3
theorem V3 : v3 = uniform 16 12 3 := certifyBroadFast 16 12 2 v2 z3 V2 (by decide +kernel)
def t3 := fetch data 6
def c3 := Tree.read (uncached 16 12 2 v2 c2) t3
theorem C3 : c3 = phase 16 12 3 := certifyFast 16 12 2 v2 c2 t3 V2 C2 (by decide +kernel)

def z4 := fetch data 7
def v4 := Tree.read (fun k => broad 16 12 7 k (memo v3)) z4
theorem V4 : v4 = uniform 16 12 4 := certifyBroadFast 16 12 3 v3 z4 V3 (by decide +kernel)
def t4 := fetch data 8
def c4 := Tree.read (uncached 16 12 3 v3 c3) t4
theorem C4 : c4 = phase 16 12 4 := certifyFast 16 12 3 v3 c3 t4 V3 C3 (by decide +kernel)

def z5 := fetch data 9
def v5 := Tree.read (fun k => broad 16 12 6 k (memo v4)) z5
theorem V5 : v5 = uniform 16 12 5 := certifyBroadFast 16 12 4 v4 z5 V4 (by decide +kernel)
def t5 := fetch data 10
def c5 := Tree.read (uncached 16 12 4 v4 c4) t5
theorem C5 : c5 = phase 16 12 5 := certifyFast 16 12 4 v4 c4 t5 V4 C4 (by decide +kernel)

def z6 := fetch data 11
def v6 := Tree.read (fun k => broad 16 12 5 k (memo v5)) z6
theorem V6 : v6 = uniform 16 12 6 := certifyBroadFast 16 12 5 v5 z6 V5 (by decide +kernel)
def t6 := fetch data 12
def c6 := Tree.read (uncached 16 12 5 v5 c5) t6
theorem C6 : c6 = phase 16 12 6 := certifyFast 16 12 5 v5 c5 t6 V5 C5 (by decide +kernel)

def z7 := fetch data 13
def v7 := Tree.read (fun k => broad 16 12 4 k (memo v6)) z7
theorem V7 : v7 = uniform 16 12 7 := certifyBroadFast 16 12 6 v6 z7 V6 (by decide +kernel)
def t7 := fetch data 14
def c7 := Tree.read (uncached 16 12 6 v6 c6) t7
theorem C7 : c7 = phase 16 12 7 := certifyFast 16 12 6 v6 c6 t7 V6 C6 (by decide +kernel)

def z8 := fetch data 15
def v8 := Tree.read (fun k => broad 16 12 3 k (memo v7)) z8
theorem V8 : v8 = uniform 16 12 8 := certifyBroadFast 16 12 7 v7 z8 V7 (by decide +kernel)
def t8 := fetch data 16
def c8 := Tree.read (uncached 16 12 7 v7 c7) t8
theorem C8 : c8 = phase 16 12 8 := certifyFast 16 12 7 v7 c7 t8 V7 C7 (by decide +kernel)

def z9 := fetch data 17
def v9 := Tree.read (fun k => broad 16 12 2 k (memo v8)) z9
theorem V9 : v9 = uniform 16 12 9 := certifyBroadFast 16 12 8 v8 z9 V8 (by decide +kernel)
def t9 := fetch data 18
def c9 := Tree.read (uncached 16 12 8 v8 c8) t9
theorem C9 : c9 = phase 16 12 9 := certifyFast 16 12 8 v8 c8 t9 V8 C8 (by decide +kernel)

def z10 := fetch data 19
def v10 := Tree.read (fun k => broad 16 12 1 k (memo v9)) z10
theorem V10 : v10 = uniform 16 12 10 := certifyBroadFast 16 12 9 v9 z10 V9 (by decide +kernel)
def t10 := fetch data 20
def c10 := Tree.read (uncached 16 12 9 v9 c9) t10
theorem C10 : c10 = phase 16 12 10 := certifyFast 16 12 9 v9 c9 t10 V9 C9 (by decide +kernel)

def b11 := fun k => broad 16 12 0 k (memo v10)
theorem B11 : b11 = uniform 16 12 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 12 0 = 20757251478701644214417940255558690304 ∧
    finishAt 16 12 16 = 6939790340727676896974607963148627804 := by
  rw [← finishTwoStagesFast_eq 16 12 0 v9 c9 V9 C9,
      ← finishTwoStagesFast_eq 16 12 16 v9 c9 V9 C9]
  decide +kernel
#print axioms result

namespace W32
theorem VX : v9 = uniform 32 12 9 := V9
theorem CX : c9 = phase 32 12 9 := C9
def f10 := uncached 32 12 9 v9 c9
theorem FH : f10 = phase 32 12 10 := phaseNext 32 12 9 _ _ V9 C9
def g10 := fun k => broad 32 12 1 k (memo v9)
theorem GH : g10 = uniform 32 12 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 12 0 k (memo g10)
theorem GK : g11 = uniform 32 12 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 12 0 = 19121544123027662845005950130277212378066 ∧
    finishAt 32 12 16 = 5790680862404955222002791986709126207147 := by
  rw [← finishTwoStagesFast_eq 32 12 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 32 12 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W32

namespace W64
theorem VX : v9 = uniform 64 12 9 := V9
theorem CX : c9 = phase 64 12 9 := C9
def f10 := uncached 64 12 9 v9 c9
theorem FH : f10 = phase 64 12 10 := phaseNext 64 12 9 _ _ V9 C9
def g10 := fun k => broad 64 12 1 k (memo v9)
theorem GH : g10 = uniform 64 12 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 12 0 k (memo g10)
theorem GK : g11 = uniform 64 12 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 12 0 = 20424341467581609604001430960256883273586217 ∧
    finishAt 64 12 16 = 5680740882348006701571136370455248462844204 := by
  rw [← finishTwoStagesFast_eq 64 12 0 v9 c9 VX CX,
      ← finishTwoStagesFast_eq 64 12 16 v9 c9 VX CX]
  decide +kernel
#print axioms result
end W64

end Alias29.Integer.Alias29Check12Fast
