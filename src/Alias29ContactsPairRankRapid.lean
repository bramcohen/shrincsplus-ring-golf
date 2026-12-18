import Alias29ContactsPairRankEval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000
namespace RapidRank
variable (b : ℕ) (v : Bool) (R : ℕ)
def center (x y z w : ℕ) :=
  let n := cap b+1
  (if n≤x then 8*(cnt b n n n n) else 0) + (if n≤y then 4*(cnt b x n n n) else 0) + (if n≤z then 2*(cnt b x y n n) else 0) + (if n≤w then 1*(cnt b x y z n) else 0) + 1*(cnt b x y z w)*R
def offer0 (x y z w : ℕ) :=
  let n := cap b+1
  (if n≤x then 16*radix b else 0) + ((if v then 0 else 32*(cnt b x n n n)) +
    ((if n≤y then 8*(cnt b n n n n) else 0) + ((if n≤z then 4*(cnt b n y n n) else 0) + ((if n≤w then 2*(cnt b n y z n) else 0) + (2*(cnt b n y z w)*R + 0)))))
def offer1 (x y z w : ℕ) :=
  let n := cap b+1
  (if n≤y then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n y n n)) +
    ((if n≤z then 8*(cnt b n n n n) else 0) + ((if n≤w then 4*(cnt b n n z n) else 0) + (4*(cnt b n n z w)*R + 0))))
def offer2 (x y z w : ℕ) :=
  let n := cap b+1
  (if n≤z then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n n z n)) +
    ((if n≤w then 8*(cnt b n n n n) else 0) + (8*(cnt b n n n w)*R + 0)))
def offer3 (x y z w : ℕ) :=
  let n := cap b+1
  (if n≤w then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n n n w)) +
    (16*(cnt b n n n n)*R + 0))

theorem centerEq (t : Quad) :
    centerDigits b t R = center b R (t 0) (t 1) (t 2) (t 3) := by
  rfl
theorem offerEq0 (t : Quad) :
    offAmount b v t R 0 = offer0 b v R (t 0) (t 1) (t 2) (t 3) := by
  rfl
theorem offerEq1 (t : Quad) :
    offAmount b v t R 1 = offer1 b v R (t 0) (t 1) (t 2) (t 3) := by
  rfl
theorem offerEq2 (t : Quad) :
    offAmount b v t R 2 = offer2 b v R (t 0) (t 1) (t 2) (t 3) := by
  rfl
theorem offerEq3 (t : Quad) :
    offAmount b v t R 3 = offer3 b v R (t 0) (t 1) (t 2) (t 3) := by
  rfl
#print axioms offerEq0
end RapidRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
