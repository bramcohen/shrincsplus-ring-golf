import Alias29Check27A
namespace Alias29.Integer.Alias29Check27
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
def v1 := mkV 16 27 0 v0 data 1
theorem V1 : v1 = uniform 16 27 1 := cv 16 27 0 v0 data 1 V0
def c1 := mkC 16 27 0 v0 a0 data 2
theorem C1 : c1 = phase 16 27 1 := cc 16 27 0 v0 a0 data 2 V0 A0
end

def v2 := mkV 16 27 1 v1 data 3
theorem V2 : v2 = uniform 16 27 2 := cv 16 27 1 v1 data 3 V1
def c2 := mkC 16 27 1 v1 c1 data 4
theorem C2 : c2 = phase 16 27 2 := cc 16 27 1 v1 c1 data 4 V1 C1

def v3 := mkV 16 27 2 v2 data 5
theorem V3 : v3 = uniform 16 27 3 := cv 16 27 2 v2 data 5 V2
def c3 := mkC 16 27 2 v2 c2 data 6
theorem C3 : c3 = phase 16 27 3 := cc 16 27 2 v2 c2 data 6 V2 C2
end

def v4 := mkV 16 27 3 v3 data 7
theorem V4 : v4 = uniform 16 27 4 := cv 16 27 3 v3 data 7 V3
def c4 := mkC 16 27 3 v3 c3 data 8
theorem C4 : c4 = phase 16 27 4 := cc 16 27 3 v3 c3 data 8 V3 C3

def v5 := mkV 16 27 4 v4 data 9
theorem V5 : v5 = uniform 16 27 5 := cv 16 27 4 v4 data 9 V4
def c5 := mkC 16 27 4 v4 c4 data 10
theorem C5 : c5 = phase 16 27 5 := cc 16 27 4 v4 c4 data 10 V4 C4
end

def v6 := mkV 16 27 5 v5 data 11
theorem V6 : v6 = uniform 16 27 6 := cv 16 27 5 v5 data 11 V5
def c6 := mkC 16 27 5 v5 c5 data 12
theorem C6 : c6 = phase 16 27 6 := cc 16 27 5 v5 c5 data 12 V5 C5

def v7 := mkV 16 27 6 v6 data 13
theorem V7 : v7 = uniform 16 27 7 := cv 16 27 6 v6 data 13 V6
def c7 := mkC 16 27 6 v6 c6 data 14
theorem C7 : c7 = phase 16 27 7 := cc 16 27 6 v6 c6 data 14 V6 C6
end

def v8 := mkV 16 27 7 v7 data 15
theorem V8 : v8 = uniform 16 27 8 := cv 16 27 7 v7 data 15 V7
def c8 := mkC 16 27 7 v7 c7 data 16
theorem C8 : c8 = phase 16 27 8 := cc 16 27 7 v7 c7 data 16 V7 C7

def v9 := mkV 16 27 8 v8 data 17
theorem V9 : v9 = uniform 16 27 9 := cv 16 27 8 v8 data 17 V8
def c9 := mkC 16 27 8 v8 c8 data 18
theorem C9 : c9 = phase 16 27 9 := cc 16 27 8 v8 c8 data 18 V8 C8
end

def v10 := mkV 16 27 9 v9 data 19
theorem V10 : v10 = uniform 16 27 10 := cv 16 27 9 v9 data 19 V9
def c10 := mkC 16 27 9 v9 c9 data 20
theorem C10 : c10 = phase 16 27 10 := cc 16 27 9 v9 c9 data 20 V9 C9

def b11 := fun k => broad 16 27 0 k (memo v10)
theorem B11 : b11 = uniform 16 27 11 := by unfold b11; rw [V10]; rfl

theorem result :
    finishAt 16 27 0 = 33870993459301673940539810037071797310993048083852050972706 ∧
    finishAt 16 27 16 = 25639395078369500040092110287641683159359876048634765816456 := finish2 16 27 v9 c9 V9 C9

namespace W32
theorem VX : v9 = uniform 32 27 9 := V9
theorem CX : c9 = phase 32 27 9 := C9
def f10 := uncached 32 27 9 v9 c9
theorem FH : f10 = phase 32 27 10 := phaseNext 32 27 9 _ _ V9 C9
def g10 := fun k => broad 32 27 1 k (memo v9)
theorem GH : g10 = uniform 32 27 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 32 27 0 k (memo g10)
theorem GK : g11 = uniform 32 27 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 32 27 0 = 842123041678296088768673949512564571327353536555739920728074467963 ∧
    finishAt 32 27 16 = 565471707890030998013537529973661954572524474037388867394269628529 := finish2 32 27 v9 c9 VX CX
end W32

namespace W64
theorem VX : v9 = uniform 64 27 9 := V9
theorem CX : c9 = phase 64 27 9 := C9
def f10 := uncached 64 27 9 v9 c9
theorem FH : f10 = phase 64 27 10 := phaseNext 64 27 9 _ _ V9 C9
def g10 := fun k => broad 64 27 1 k (memo v9)
theorem GH : g10 = uniform 64 27 10 := by unfold g10; rw [VX]; rfl
def g11 := fun k => broad 64 27 0 k (memo g10)
theorem GK : g11 = uniform 64 27 11 := by unfold g11; rw [GH]; rfl
theorem result :
    finishAt 64 27 0 = 28933346750422688749687992092182775725537195159526724944634651974655791442 ∧
    finishAt 64 27 16 = 18688773317801193788641248168027349334577283277971767860410573792142361732 := finish2 64 27 v9 c9 VX CX
end W64

end Alias29.Integer.Alias29Check27
