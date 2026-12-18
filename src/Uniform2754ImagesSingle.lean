import Uniform2754ImagesErase
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls Uniform2754.Calls.Fixed
open Uniform2754.Calls.Hypertree (TopTable Path topCalls)
open Alias29.U2754.Digest (Answer)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600

variable (sk : SecretKey) (m : Message) (n : ℕ) (hn : n ≤ 2^64)
    (seed : BitVec 128) (build : Context → TopTable → Setup) (fallback : Context → Path)

def singleCount (c : Context) := actual sk m n hn seed build fallback (c,fun _ => 0)

theorem sameCount (c : Context) (y : Wire.Table) :
    singleCount sk m n hn seed build fallback c = actual sk m n hn seed build fallback (c,y) := by
  let e := prior (context (c,y))
  let w := fields seed (c,y)
  let f := answers sk m n hn (context (c,y))
  exact congrArg (fun k => topCalls w.2.1 + 1 + k)
    (calls_same seed e (build e w.2.1) (fallback e) c (fun _ => 0) y w.2.2
      (start e w.2.1) n 0 f)

theorem oneTable :
    (𝔼 c,R ^ singleCount sk m n hn seed build fallback c) < (2:ℝ)^16 := by
  refine lt_of_eq_of_lt ?_ (streamBound sk m n hn seed build fallback)
  conv_rhs => rw [ex_prod]
  apply expect_congr rfl
  intro c _
  simp only [← sameCount,Fintype.expect_const]
#print axioms oneTable
end
end Alias29.U2754.Images.Bank
