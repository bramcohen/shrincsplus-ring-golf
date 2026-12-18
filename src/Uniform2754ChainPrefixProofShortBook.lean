import Uniform2754ChainPrefixProofLastPage
import Uniform2754ChainPrefixProofShortBits
import Uniform2754ChainPrefixProofBalance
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


open _root_.Alias29.Radix
def pair (b : Fin 11) (c k e l : ℕ) (i flag : Bool) (neg : Bool) (R : ℕ) :=
  bitsSum b c k (fun j => if j then l else e) R i flag neg

def size (F : Bool → ℕ → ℕ) := F false 1 + F true 1 + 1

def digit (F : Bool → ℕ → ℕ) (neg : Bool) (j : ℕ) :=
  unpack (size F) (F neg (size F)) j

def validDigits (F : Bool → ℕ → ℕ) (N : ℕ) :=
  ∀ j : Fin (N+1), digit F true j.val ≤ digit F false j.val

def valueAt (F : Bool → ℕ → ℕ) (j : ℕ) :=
  digit F false j - digit F true j

def library (N : ℕ) (b : Fin 11) (c : ℕ) : Library N :=
  fun k i e l flag j => valueAt (pair b c k e l i flag) j.val

theorem certifiedTable {N : ℕ} (hn : n ≤ N) (hb : 2 ≤ b.val) (hc : c<4)
    (h : ∀ k i e l, k+e+l ≤ n → ∀ flag, validDigits (pair b c k e l i flag) N) :
    Complete N n b c u (library N b c) := by
  intro k i _
  refine tableOK hn (fun e l flag => size (pair b c k e l i flag)) ?_
  intro e l he flag
  have eq : unsigned b c u k i (fun j => if j then l else e) flag = pair b c k e l i flag := by
    funext q R
    exact sumBits b c u k _ R i flag q hb hc
  rw [eq]
  constructor
  · intro q
    unfold size
    cases q <;> omega
  intro j
  exact (Nat.sub_add_cancel (h k i e l he flag j)).symm

#print axioms certifiedTable
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
