import Amounts
import Schedule
import Alt131
namespace Short2755.Primary
open Windows Coverage Credit
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
inductive Mode where
 | equal | mixed | single
def d : Mode → ℚ | .equal => Joint.d | .mixed => 84/100 | .single => 93/100
def D (m : Mode) := d m/2^127
def one : Mode → ℚ | .equal => 1/2 | .mixed => 1/4 | .single => 1/12
def two : Mode → ℚ | .equal => 1/2 | .mixed => 3/4 | .single => 1
def light : Mode → ℚ
 | .equal => 1
 | .mixed => 2260691857/2741284764
 | .single => 1020957613/1370642382
def base := Alt131.c * 2^127
def target (m : Mode) (w : Row) : Inputs :=
 let a := part true w
 let b := part false w
 let h := b.h + one m*a.h
 let z := Assessment.ceiling true w
 ⟨max (b.m + one m*a.m) (base-d m+h),h,z.u,z.f,
   b.v+two m*a.v,light m*(b.l+two m*a.l)⟩
def gap (x : Inputs) (m : Mode) := x.m-x.h-base+d m
def cost (x : Inputs) (m : Mode) :=
 (x.v+x.m^2/10^6+gap x m ^ 2)/(4*d m) + x.h+x.l+x.u+x.f
end Short2755.Primary
