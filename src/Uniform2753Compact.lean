import Uniform2753Levels
namespace Uniform2753.Bridge.Tree.Levels
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def first : Plan 0 898520 :=
  let a := full (tip 0 8) 64
  let b := level a 7 16 72
  let c := level b 6 16 112
  let d := level c 5 32 198
  let e := level d 4 64 385
  let f := level e 3 128 861
  let g := level f 2 256 2430
  let h := level g 1 512 10611
  level h 0 124 898520

def middle : Plan 1 1090041 :=
  let base := full (tip 1 3) 9
  let a := full base 68
  let b := level a 7 16 75
  let next := fun p : Plan 1 75 =>
    level (level (level p 6 16 112) 5 32 185) 4 54 385
  let c := next b
  let short := next (full base 75)
  let d := level c 3 128 841
  let e := level d 2 256 2283
  let f := level e 1 512 9270
  let g := level c 3 128 841 short
  let h := level d 2 256 2283 g
  level f 0 78 1090041 (level e 1 512 9270 h)

def last : Plan 2 1328199 :=
  let a := full (tip 2 8) 61
  let b := level a 7 8 79
  let c := level b 6 16 118
  let d := level c 5 32 199
  let e := level d 4 60 395
  let f := level e 3 128 878
  let g := level f 2 256 2482
  let h := level g 1 512 10988
  level h 0 90 1328199

theorem totals :
    Cert 0 first.shape 898520 255 511 ∧ Cert 1 middle.shape 1090041 247 991 ∧
    Cert 2 last.shape 1328199 255 511 :=
  ⟨first.cert,middle.cert,last.cert⟩
#print axioms totals
end
end Uniform2753.Bridge.Tree.Levels
