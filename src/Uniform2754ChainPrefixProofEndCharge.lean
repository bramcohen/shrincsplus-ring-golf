import Uniform2754ChainPrefixProofSplitPrice
import Uniform2754ChainPrefixProofWide
import Uniform2754ChainPrefixProofRealize
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


variable {N : ℕ}
abbrev RateTable (N : ℕ) := ℕ → ℕ → Bool → Fin (N+1) → ℕ
abbrev TailTable := Bool → ℕ → ℕ → ℕ

def bill (J : TailTable) (D : ℕ) : Pay :=
  flagged (fun o a s => (J o a s : ℚ)/D)

def contracted (J : TailTable) (A : RateTable N) (k e l : ℕ) :=
  ∑ o, ∑ t : Fin (N+1), A e l o t * J o (k+e+l) t.val

def Represents (N n : ℕ) (b : Fin 11) (c u k : ℕ) (i : Bool) (A : RateTable N) :=
  ∀ e l, k+e+l ≤ n → splitSeries N b c u k i (fun j => if j then l else e)
    (fun o t => (A e l o t : ℚ)/denominator b.val (k+e+l))

theorem invoiceEq {k : ℕ} {i : Bool} {A : RateTable N} (J : TailTable) (D : ℕ)
    (hn : n ≤ N) (cert : Represents N n b c u k i A)
    (e l : ℕ) (hl : k+e+l ≤ n) :
    quoteEnd (canonical N (bill J D)) b c u k i e l =
    (contracted J A k e l:ℚ)/denominator b.val (k+e+l)/D := by
  have eq := splitPrice (fun o a s => (J o a s : ℚ)/D) b c u k i
    (fun j => if j then l else e) _ (cert e l hl) (hl.trans hn)
  rw [quoteEnd,readScan,bill,eq]
  suffices ez : (∑ o, ∑ t : Fin (N+1),
        ((A e l o t:ℚ)/denominator b.val (k+e+l)) * ((J o (k+e+l) t.val:ℚ)/D)) =
        (contracted J A k e l:ℚ)/denominator b.val (k+e+l)/D by
    change max 0 _ = _
    simp only [Bool.false_eq_true,↓reduceIte,ez]
    exact max_eq_right (by positivity)
  simp only [contracted,Nat.cast_sum,Nat.cast_mul,sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open Packed
theorem endCharge {k : ℕ} {i : Bool} {A : RateTable N} (J : TailTable) (D : ℕ)
    (hn : n ≤ N) (cert : Represents N n b c u k i A) (L : List Pair)
    (hd : 0 < den u b.val) (hL : k+L.length ≤ n) :
    schedule (L.map (fraction (den u b.val)))
      (quoteEnd (canonical N (bill J D)) b c u k i) 0 0 =
    (Packed.branch u b.val n k L (contracted J A k):ℚ)/Packed.scale u b.val n D :=
  Packed.branchEq _ _ _ _ _ _ _ _ hd hL (invoiceEq J D hn cert)

#print axioms endCharge
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
