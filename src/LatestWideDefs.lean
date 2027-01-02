import TrioEarlyNums
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace Window
abbrev WideLoad (q : ℕ) := q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22
def capAWide (q : ℕ) : ℚ :=
  (if q < 10 then 1 else ([21369,25677,30556,36169,42535,49734,57927,67118,77463,89127,102196,116691,133109] : List ℚ).getD (q-10) 1)
def capCWide (q : ℕ) : ℚ :=
  (if q < 10 then 1 else ([1329,1520,1734,1973,2241,2539,2870,3237,3642,4088,4578,5115,5703] : List ℚ).getD (q-10) 1)
def squareCeilingWide (q : ℕ) : ℕ :=
  (if q < 10 then 1 else ([5871798028,9373830174,14656727769,22565266896,34223939140,51168352845,75617996311,110375360134,159364878024,227903083835,322818768720,452715292458,630858894187] : List ℕ).getD (q-10) 1)

namespace Early
def allowanceWide (q : ℕ) (r b : Bool) : ℚ :=
  (if r then (if b then if q=10 then 498 else if q=11 then 516 else if q=12 then 534 else if q=13 then 553 else if q=14 then 572 else if q=15 then 591 else if q=16 then 611 else if q=17 then 631 else if q=18 then 651 else if q=19 then 672 else if q=20 then 694 else if q=21 then 715 else if q=22 then 738 else 1 else if q=10 then 269 else if q=11 then 284 else if q=12 then 298 else if q=13 then 313 else if q=14 then 328 else if q=15 then 344 else if q=16 then 360 else if q=17 then 376 else if q=18 then 393 else if q=19 then 410 else if q=20 then 427 else if q=21 then 445 else if q=22 then 464 else 1) else if q=10 then 452 else if q=11 then 503 else if q=12 then 553 else if q=13 then 603 else if q=14 then 653 else if q=15 then 702 else if q=16 then 752 else if q=17 then 802 else if q=18 then 852 else if q=19 then 903 else if q=20 then 954 else if q=21 then 1005 else if q=22 then 1056 else 1)/100
def budgetWide (q : ℕ) := 64 + (4*(allowanceWide q false false+allowanceWide q false true) +
      (q-4:ℕ)*(allowanceWide q true false+allowanceWide q true true))
end Early
end Window
end
end Short2755.Primary.TrioCross
