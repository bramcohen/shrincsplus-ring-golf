import Uniform2754ChainPrefixProofPanelAvg
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed


abbrev Table := Bool → Bool → Window → ℕ
abbrev Pool := Bool → Bool → ℕ → ℕ → ℕ

def decode (s : ℕ) (T : Table) : Scalar := fun i j w => (T i j w:ℚ)/s
def unpackPool (s : ℕ) (T : Pool) : Coarse.Price := fun i j k r => (T i j k r:ℚ)/s
def lane (a l : ℕ) (d : Bool) := if d then l else a
def fineSum (u b n : ℕ) (w : Window) (i j : Bool) (T : Table) (a l : ℕ) :=
  subtotal u b w.k (lane a l) i (fun d t x =>
    T (pending d) (paid j d) (move w n (w.k+a+l) x t))
def poolSum (u b n k r : ℕ) (i j : Bool) (T : Pool) (a l : ℕ) :=
  subtotal u b k (lane a l) i (fun d _ x =>
    T (pending d) (paid j d) x (min (n-x) (r+(k+a+l-x))))

theorem fineEq (u b n : ℕ) (w : Window) (i j : Bool) (T : Table) (s a l : ℕ)
    (h : w.k+a+l ≤ n) :
    localPrice u b n w i j (decode s T) a l =
      (fineSum u b n w i j T a l:ℚ) / denominator b (w.k+a+l) / s := by
  let F := fun (d : Mask) (t x : ℕ) => T (pending d) (paid j d) (move w n (w.k+a+l) x t)
  have e := panelAverage u b n w.k (lane a l) i
    (fun d t x => (F d t x:ℚ)/s) h
  rw [natural _ _ _ _ _ F s] at e
  exact (congrArg (max 0) e).trans (max_eq_right (by positivity))

theorem poolEq (u b n k r : ℕ) (i j : Bool) (T : Pool) (s a l : ℕ)
    (h : k+a+l ≤ n) :
    Coarse.price u b n k r i j (unpackPool s T) a l =
      (poolSum u b n k r i j T a l:ℚ) / denominator b (k+a+l) / s := by
  let F := fun (d : Mask) (_ x : ℕ) => T (pending d) (paid j d) x (min (n-x) (r+(k+a+l-x)))
  have e := panelAverage u b n k (lane a l) i
    (fun d t x => (F d t x:ℚ)/s) h
  rw [natural _ _ _ _ _ F s] at e
  exact (congrArg (max 0) e).trans (max_eq_right (by positivity))

#print axioms fineEq
#print axioms poolEq
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
