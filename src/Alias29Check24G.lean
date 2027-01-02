import Alias29Check24A
namespace Alias29.Integer.Alias29Check24
open CheckFast
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
section
section
section
section
section
def v1 := mkV 16 24 0 v0 data 1
theorem V1 : v1 = uniform 16 24 1 := cv 16 24 0 v0 data 1 V0
def c1 := mkC 16 24 0 v0 a0 data 2
theorem C1 : c1 = phase 16 24 1 := cc 16 24 0 v0 a0 data 2 V0 A0
end

def v2 := mkV 16 24 1 v1 data 3
theorem V2 : v2 = uniform 16 24 2 := cv 16 24 1 v1 data 3 V1
def c2 := mkC 16 24 1 v1 c1 data 4
theorem C2 : c2 = phase 16 24 2 := cc 16 24 1 v1 c1 data 4 V1 C1

def v3 := mkV 16 24 2 v2 data 5
theorem V3 : v3 = uniform 16 24 3 := cv 16 24 2 v2 data 5 V2
def c3 := mkC 16 24 2 v2 c2 data 6
theorem C3 : c3 = phase 16 24 3 := cc 16 24 2 v2 c2 data 6 V2 C2
end

def v4 := mkV 16 24 3 v3 data 7
theorem V4 : v4 = uniform 16 24 4 := cv 16 24 3 v3 data 7 V3
def c4 := mkC 16 24 3 v3 c3 data 8
theorem C4 : c4 = phase 16 24 4 := cc 16 24 3 v3 c3 data 8 V3 C3

def v5 := mkV 16 24 4 v4 data 9
theorem V5 : v5 = uniform 16 24 5 := cv 16 24 4 v4 data 9 V4
def c5 := mkC 16 24 4 v4 c4 data 10
theorem C5 : c5 = phase 16 24 5 := cc 16 24 4 v4 c4 data 10 V4 C4
end

def v6 := mkV 16 24 5 v5 data 11
theorem V6 : v6 = uniform 16 24 6 := cv 16 24 5 v5 data 11 V5
def c6 := mkC 16 24 5 v5 c5 data 12
theorem C6 : c6 = phase 16 24 6 := cc 16 24 5 v5 c5 data 12 V5 C5

def v7 := mkV 16 24 6 v6 data 13
theorem V7 : v7 = uniform 16 24 7 := cv 16 24 6 v6 data 13 V6
def c7 := mkC 16 24 6 v6 c6 data 14
theorem C7 : c7 = phase 16 24 7 := cc 16 24 6 v6 c6 data 14 V6 C6
end

def v8 := mkV 16 24 7 v7 data 15
theorem V8 : v8 = uniform 16 24 8 := cv 16 24 7 v7 data 15 V7
def c8 := mkC 16 24 7 v7 c7 data 16
theorem C8 : c8 = phase 16 24 8 := cc 16 24 7 v7 c7 data 16 V7 C7

def v9 := mkV 16 24 8 v8 data 17
theorem V9 : v9 = uniform 16 24 9 := cv 16 24 8 v8 data 17 V8
def c9 := mkC 16 24 8 v8 c8 data 18
theorem C9 : c9 = phase 16 24 9 := cc 16 24 8 v8 c8 data 18 V8 C8
end

def v10 := mkV 16 24 9 v9 data 19
theorem V10 : v10 = uniform 16 24 10 := cv 16 24 9 v9 data 19 V9
def c10 := mkC 16 24 9 v9 c9 data 20
theorem C10 : c10 = phase 16 24 10 := cc 16 24 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 24 0 k (memo v10)
theorem B11 : b11 = uniform 16 24 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 24 0 = 2241038274040312335893256088748966515494650782135997179 ∧
    finishAt 16 24 16 = 1492690735491505077874301397062424430978987635163340929 := finish2 16 24 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 24 9 := V9
theorem CX : c9 = phase 32 24 9 := C9
def f10 := uncached 32 24 9 v9 c9
theorem FH : f10 = phase 32 24 10 := phaseNext 32 24 9 _ _ V9 C9
def g10 := fun k => broad 32 24 1 k (memo v9)
theorem GH : g10 = uniform 32 24 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 24 0 k (memo g10)
theorem GK : g11 = uniform 32 24 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 24 0 = 7867739726009900388232335088547004215413328082856148184280087 ∧
    finishAt 32 24 16 = 4793066872118159137849943606921202328140651714911286648066375 := finish2 32 24 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 24 9 := V9
theorem CX : c9 = phase 64 24 9 := C9
def f10 := uncached 64 24 9 v9 c9
theorem FH : f10 = phase 64 24 10 := phaseNext 64 24 9 _ _ V9 C9
def g10 := fun k => broad 64 24 1 k (memo v9)
theorem GH : g10 = uniform 64 24 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 24 0 k (memo g10)
theorem GK : g11 = uniform 64 24 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 24 0 = 33866075301164455100330754393412823844774068796979317755935159443424 ∧
    finishAt 64 24 16 = 19752313098533454081180080712321169787786006316931175935286153165788 := finish2 64 24 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check24
