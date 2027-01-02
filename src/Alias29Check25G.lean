import Alias29Check25A
namespace Alias29.Integer.Alias29Check25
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
def v1 := mkV 16 25 0 v0 data 1
theorem V1 : v1 = uniform 16 25 1 := cv 16 25 0 v0 data 1 V0
def c1 := mkC 16 25 0 v0 a0 data 2
theorem C1 : c1 = phase 16 25 1 := cc 16 25 0 v0 a0 data 2 V0 A0
end

def v2 := mkV 16 25 1 v1 data 3
theorem V2 : v2 = uniform 16 25 2 := cv 16 25 1 v1 data 3 V1
def c2 := mkC 16 25 1 v1 c1 data 4
theorem C2 : c2 = phase 16 25 2 := cc 16 25 1 v1 c1 data 4 V1 C1

def v3 := mkV 16 25 2 v2 data 5
theorem V3 : v3 = uniform 16 25 3 := cv 16 25 2 v2 data 5 V2
def c3 := mkC 16 25 2 v2 c2 data 6
theorem C3 : c3 = phase 16 25 3 := cc 16 25 2 v2 c2 data 6 V2 C2
end

def v4 := mkV 16 25 3 v3 data 7
theorem V4 : v4 = uniform 16 25 4 := cv 16 25 3 v3 data 7 V3
def c4 := mkC 16 25 3 v3 c3 data 8
theorem C4 : c4 = phase 16 25 4 := cc 16 25 3 v3 c3 data 8 V3 C3

def v5 := mkV 16 25 4 v4 data 9
theorem V5 : v5 = uniform 16 25 5 := cv 16 25 4 v4 data 9 V4
def c5 := mkC 16 25 4 v4 c4 data 10
theorem C5 : c5 = phase 16 25 5 := cc 16 25 4 v4 c4 data 10 V4 C4
end

def v6 := mkV 16 25 5 v5 data 11
theorem V6 : v6 = uniform 16 25 6 := cv 16 25 5 v5 data 11 V5
def c6 := mkC 16 25 5 v5 c5 data 12
theorem C6 : c6 = phase 16 25 6 := cc 16 25 5 v5 c5 data 12 V5 C5

def v7 := mkV 16 25 6 v6 data 13
theorem V7 : v7 = uniform 16 25 7 := cv 16 25 6 v6 data 13 V6
def c7 := mkC 16 25 6 v6 c6 data 14
theorem C7 : c7 = phase 16 25 7 := cc 16 25 6 v6 c6 data 14 V6 C6
end

def v8 := mkV 16 25 7 v7 data 15
theorem V8 : v8 = uniform 16 25 8 := cv 16 25 7 v7 data 15 V7
def c8 := mkC 16 25 7 v7 c7 data 16
theorem C8 : c8 = phase 16 25 8 := cc 16 25 7 v7 c7 data 16 V7 C7

def v9 := mkV 16 25 8 v8 data 17
theorem V9 : v9 = uniform 16 25 9 := cv 16 25 8 v8 data 17 V8
def c9 := mkC 16 25 8 v8 c8 data 18
theorem C9 : c9 = phase 16 25 9 := cc 16 25 8 v8 c8 data 18 V8 C8
end

def v10 := mkV 16 25 9 v9 data 19
theorem V10 : v10 = uniform 16 25 10 := cv 16 25 9 v9 data 19 V9
def c10 := mkC 16 25 9 v9 c9 data 20
theorem C10 : c10 = phase 16 25 10 := cc 16 25 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 25 0 k (memo v10)
theorem B11 : b11 = uniform 16 25 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 25 0 = 55099448308047658078093584305431992645808594534239518452 ∧
    finishAt 16 25 16 = 38284418561810907363022004020614113076447384664854752827 := finish2 16 25 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 25 9 := V9
theorem CX : c9 = phase 32 25 9 := C9
def f10 := uncached 32 25 9 v9 c9
theorem FH : f10 = phase 32 25 10 := phaseNext 32 25 9 _ _ V9 C9
def g10 := fun k => broad 32 25 1 k (memo v9)
theorem GH : g10 = uniform 32 25 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 25 0 k (memo g10)
theorem GK : g11 = uniform 32 25 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 25 0 = 376384173724117167121705816072060818418096240100584387247532484 ∧
    finishAt 32 25 16 = 237248126565079127112642708535512616385746572275438289677636109 := finish2 32 25 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 25 9 := V9
theorem CX : c9 = phase 64 25 9 := C9
def f10 := uncached 64 25 9 v9 c9
theorem FH : f10 = phase 64 25 10 := phaseNext 64 25 9 _ _ V9 C9
def g10 := fun k => broad 64 25 1 k (memo v9)
theorem GH : g10 = uniform 64 25 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 25 0 k (memo g10)
theorem GK : g11 = uniform 64 25 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 25 0 = 3239053429774671667620463600103225523475427861745756521179273714207850 ∧
    finishAt 64 25 16 = 1958320519461918665050308235272924866640950917351156719454229945077685 := finish2 64 25 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check25
