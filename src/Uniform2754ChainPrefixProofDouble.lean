import Uniform2754ChainPrefixProofSecond
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Double
set_option maxHeartbeats 500000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 500000
open _root_.Alias29.PairLite (series)

def piece (e : ℕ) (i flag neg : Bool) (R T : ℕ) (mass : ℕ) (top : Bool) (x y z : ℕ) :=
  let a := !top && !neg
  if (top && neg) || ((i || a) != flag) then 0 else
  let off := (if top then 32400 else 0) + 32*x + 8*y*R
  let off' := 32*y + 32400*R
  let k := (if i then 2 else 0) + (if a then 2 else 0)
  let pay := (if i then 259200*(32400+off) else 2) * (if a then 259200*(32400+off') else 2)
  let v := (if top then 16200 else 0) + 4*z*R
  mass * (if flag then 4 else 16) * pay * e.descFactorial k * (off+off')^(e-k) *
    series (v*T) (28-e)

def amount (e : ℕ) (i flag neg : Bool) (R T : ℕ) :=
  let f := piece e i flag neg R T
  ((((((f 19 false 0 0 0 +
  f 26 false 0 296 0) +
  (f 32 false 0 605 0 +
  f 38 false 0 913 0)) +
  ((f 45 false 0 1207 0 +
  f 52 false 0 1477 0) +
  (f 45 false 0 1710 0 +
  f 38 false 0 1891 0))) +
  (((f 26 false 295 0 0 +
  f 32 false 295 296 19) +
  (f 39 false 295 605 45 +
  f 45 false 295 913 77)) +
  ((f 51 false 295 1207 115 +
  f 45 false 295 1477 160) +
  (f 39 false 295 1710 212 +
  (f 32 false 295 1891 257 +
  f 32 false 604 0 0))))) +
  ((((f 39 false 604 296 45 +
  f 45 false 604 605 103) +
  (f 51 false 604 913 174 +
  f 45 false 604 1207 257)) +
  ((f 39 false 604 1477 353 +
  f 32 false 604 1710 450) +
  (f 25 false 604 1891 534 +
  f 39 false 912 0 0))) +
  (((f 45 false 912 296 77 +
  f 51 false 912 605 174) +
  (f 45 false 912 913 290 +
  f 39 false 912 1207 424)) +
  ((f 32 false 912 1477 565 +
  f 26 false 912 1710 701) +
  (f 19 false 912 1891 817 +
  (f 45 false 1208 0 0 +
  f 52 false 1208 296 116)))))) +
  (((((f 45 false 1208 605 258 +
  f 38 false 1208 913 425) +
  (f 32 false 1208 1207 604 +
  f 26 false 1208 1477 784)) +
  ((f 19 false 1208 1710 952 +
  f 13 false 1208 1891 1094) +
  (f 52 false 1478 0 0 +
  f 45 false 1478 296 161))) +
  (((f 38 false 1478 605 355 +
  f 32 false 1478 913 567) +
  (f 26 false 1478 1207 784 +
  f 19 false 1478 1477 996)) +
  ((f 13 false 1478 1710 1190 +
  f 7 false 1478 1891 1351) +
  (f 45 false 1710 0 0 +
  (f 38 false 1710 296 213 +
  f 32 false 1710 605 452))))) +
  ((((f 26 false 1710 913 702 +
  f 19 false 1710 1207 951) +
  (f 13 false 1710 1477 1189 +
  f 7 false 1710 1710 1402)) +
  ((f 38 false 1890 0 0 +
  f 32 false 1890 296 258) +
  (f 26 false 1890 605 535 +
  (f 19 false 1890 913 817 +
  f 13 false 1890 1207 1092)))) +
  (((f 7 false 1890 1477 1349 +
  f 296 true 2025 0 0) +
  (f 309 true 2025 296 296 +
  f 308 true 2025 605 605)) +
  ((f 294 true 2025 913 913 +
  f 270 true 2025 1207 1207) +
  (f 233 true 2025 1477 1477 +
  (f 181 true 2025 1710 1710 +
  f 134 true 2025 1891 1891)))))))

def pairAt (e : ℕ) (i flag neg : Bool) :=
  let X := amount e i flag neg 1 1 + 1
  (X,amount e i flag neg X (X^29))

def good (e : ℕ) (i flag neg : Bool) :=
  (fastBase 8 1 (28-e) neg e 0 i flag,fastStorage 8 1 (28-e) neg e 0 i flag) = pairAt e i flag neg

instance (e : ℕ) (i flag neg : Bool) : Decidable (good e i flag neg) := by unfold good;infer_instance

theorem pilot : ∀ i flag neg, good 8 i flag neg := by decide +kernel
#print axioms pilot
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Double
