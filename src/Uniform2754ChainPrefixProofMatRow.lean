import Uniform2754ChainPrefixProofFetch
import Uniform2754ChainPrefixProofRealize
import Alias29ContactsPairKernelVectorEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
noncomputable section
open Contacts Paths Finset
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

abbrev Schedule := Bool → Window → ℕ
abbrev Reserve := Bool → ℕ → ℕ → ℕ
def detailTable (Q : Schedule) : Table := fun i _ => Q i
def poolTable (P : Reserve) : Pool := fun i _ => P i

def applyRow (u b k e l L : ℕ) (i : Bool) (F : Bool → ℕ → ℕ → ℕ) :=
  ∑ s ∈ range (k+e+l+1), ∑ a : Fin 3, ∑ o : Bool, fetch u b e l L i o a k s * F o a.val s

theorem exactFine (u b n e l L : ℕ) (w : Window) (i j : Bool) (Q : Schedule) (h : w.k ≤ L) :
    fineSum u b n w i j (detailTable Q) e l =
      applyRow u b w.k e l L i (fun o a s => Q o (move w n (w.k+e+l) s a)) :=
  collect u b e l L i w.k h (fun o a s => Q o (move w n (w.k+e+l) s a))

theorem exactPool (u b n k r e l L : ℕ) (i j : Bool) (B : Reserve) (h : k ≤ L) :
    poolSum u b n k r i j (poolTable B) e l =
      applyRow u b k e l L i (fun o _ s => B o s (min (n-s) (r+(k+e+l-s)))) :=
  collect u b e l L i k h (fun o _ s => B o s (min (n-s) (r+(k+e+l-s))))
end
section
open Finset _root_.Alias29.Radix
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

abbrev Deck := ℕ → ℕ → Bool → Bool → ℕ → ℕ × ℕ
abbrev Gain := Bool → ℕ → ℕ → ℕ
def atCell (A : Deck) (n k e l : ℕ) (i o : Bool) (a s : ℕ) :=
  let (R,Z) := A e l i o a
  ((Z / (R^(n+1))^k) % R^(n+1)) / R^s % R

def applyPacked (A : Deck) (bits n k d : ℕ) (i : Bool) (G : Gain) (e : ℕ) :=
  _root_.Alias29.PairLite.dot bits (d+1) ((k+d+1)*6)
    (fun h => _root_.Alias29.PairLite.flat (atCell A n k h (d-h) i)) (_root_.Alias29.PairLite.flat G) e

def Agrees (A : Deck) (n u b : ℕ) :=
  ∀ e l, e+l ≤ n → ∀ i o (a : Fin 3), A e l i o a.val =
    (radixFor u b e l (n-(e+l)) i o a, slab u b e l (n-(e+l)) i o a)

theorem unpackAt (R Z t : ℕ) : unpack R Z t = (Z / R^t) % R := by
  induction t generalizing Z with
  | zero => simp [unpack]
  | succ t ih => rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']

theorem byPacket {A : Deck} {n u b : ℕ} (ok : Agrees A n u b)
    (bits k e l : ℕ) (i : Bool) (G : Gain) (h : k+e+l ≤ n) :
    applyPacked A bits n k (e+l) i G e = applyRow u b k e l (n-(e+l)) i G := by
  rw [applyPacked,_root_.Alias29.PairLite.dotEq _ _ _ _ _ _ (by omega)]
  refine (_root_.Alias29.PairLite.flatten _ (atCell A n k e (e+l-e) i) G).trans ?_
  rw [show e+l-e=l by omega,←add_assoc]
  unfold applyRow
  refine sum_congr rfl fun s hs => sum_congr rfl fun a _ => sum_congr rfl fun o _ => ?_
  rw [atCell,ok e l (by omega)]
  simp only [fetch,unpackAt,show n-(e+l)+e+l+1=n+1 by omega]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
