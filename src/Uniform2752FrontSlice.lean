import Uniform2752FrontStream

/-! A local kernel test. Prefixes may share deletion keys. -/
namespace Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveProfileA

def route (n : Nat) (k : BinKey) : Bool :=
  let code := (k.1 ++ [69] ++ k.2.1).foldl (fun x d => 71*x+d+1) 0
  code / 2^n % 2 == 1

def slice : List (BinKey × Profile) :=
  ((chunkA arcsL 23).filter fun p =>
    !(p.length == 3 && gapA arcsL 0 p == 0) && colOfA arcsL p == 1).flatMap emit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem slice_check :
    splitSum route (rawG 29 66 [289,405,637,1101,2029] 2 2) 14 slice =
      40700010252424606118271243117028241221392426722859314265331675 := by
  decide +kernel

#print axioms slice_check
end Uniform2752FrontBuckets
