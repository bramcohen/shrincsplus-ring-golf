import Uniform2754ChainPrefixProofSparse
import Uniform2754ChainPrefixProofLarger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000


noncomputable section
variable (u b n k : ℕ) (L : List Packed.Pair)

def row (H : ℕ → ℕ → Cell) (d : ℕ) :=
  let R := Packed.base L
  let Z := Packed.packed L n
  times (den u b ^ (n-d)) (series (fun e =>
    times ((Z/R^slot n d e)%R)
      (times ((16*radix b)^(n-(k+e+(d-e)))) (H e (d-e)))) (d+1))

theorem rowOK {H : ℕ → ℕ → Cell} {G : ℕ → ℕ → ℕ}
    (h : ∀ e l, Sound (H e l) (G e l)) (d : ℕ) :
    Sound (row u b n k L H d)
      (batchRow n (den u b) (Packed.base L) (Packed.packed L n) (Packed.bump b n k G) d) := by
  unfold row batchRow
  apply timesOK
  apply seriesOK
  intro e _
  rw [unpackAt]
  exact timesOK _ (timesOK _ (h _ _))

def segment (cut stop : ℕ) (H : ℕ → ℕ → Cell) :=
  let start := min (n+1) cut
  series (fun j => row u b n k L H (start+j)) (min (n+1) stop-start)

theorem segmentOK {H : ℕ → ℕ → Cell} {G : ℕ → ℕ → ℕ}
    (h : ∀ e l, Sound (H e l) (G e l)) (cut stop : ℕ) (hc : cut ≤ stop) :
    Sound (segment u b n k L cut stop H)
      (compact u b n k L stop G - compact u b n k L cut G) := by
  have eq := sum_range_add (fun d => batchRow n (den u b) (Packed.base L)
      (Packed.packed L n) (Packed.bump b n k G) d) (min (n+1) cut)
      (min (n+1) stop - min (n+1) cut)
  rw [Nat.add_sub_of_le (by omega)] at eq
  unfold compact
  rw [eq,Nat.add_sub_cancel_left]
  exact seriesOK _ fun j _ => rowOK u b n k L h _

theorem initialOK {H : ℕ → ℕ → Cell} {G : ℕ → ℕ → ℕ}
    (h : ∀ e l, Sound (H e l) (G e l)) (cut : ℕ) :
    Sound (segment u b n k L 0 cut H) (compact u b n k L cut G) := by
  have p := segmentOK u b n k L h 0 cut (Nat.zero_le _)
  simpa only [compact,Nat.min_zero,sum_range_zero,Nat.sub_zero] using p

end
noncomputable section
structure PartialPage where
  kept : Bool → Window → Cell
  other : Bool → ℕ → ℕ → Cell

structure Checks (P : PartialPage) (S : Sheet) : Prop where
  left : ∀ i w, Sound (P.kept i w) (S.kept i w)
  right : ∀ i k r, Sound (P.other i k r) (S.other i k r)

def raisePage (P : PartialPage) : PartialPage :=
  {P with kept := fun i w => P.kept i (Badges.boost w)}

theorem raiseOK {P : PartialPage} {S : Sheet} (h : Checks P S) :
    Checks (raisePage P) (boosted S) := ⟨fun i w => h.left i _,h.right⟩

variable (u b n N : ℕ) (A : Deck) (P : PartialPage)

def detailCost (w : Window) (i : Bool) (cut : ℕ) :=
  segment u b n w.k (Packed.detail u b n w) 0 cut (fun e l =>
    contract A N w.k e l i (fun o a s => P.kept o (move w n (w.k+(e+l)) s a)))

def poolCost (k r : ℕ) (i : Bool) (cut : ℕ) :=
  segment u b n k (Packed.pool u b n k r) (min (n+1) cut) (n+1) (fun e l =>
    contract A N k e l i (fun o _ s => P.other o s (min (n-s) (r+(k+(e+l)-s)))))

variable {S : Sheet} (h : Checks P S) (bits : ℕ)
include h

theorem detailOK (w : Window) (i : Bool) (cut : ℕ) :
    Sound (detailCost u b n N A P w i cut)
      (Larger.keepRows u b n bits N A w i S.kept cut) := by
  unfold detailCost Larger.keepRows
  apply initialOK
  intro e l
  exact contractOK _ _ _ _ _ _ _ _ _ (fun o a s => h.left o _)

theorem poolOK (k r : ℕ) (i : Bool) (cut : ℕ) :
    Sound (poolCost u b n N A P k r i cut)
      (Larger.poolRows u b n bits N A k r i S.other (n+1) -
       Larger.poolRows u b n bits N A k r i S.other cut) := by
  have eq : Larger.poolRows u b n bits N A k r i S.other cut =
      Larger.poolRows u b n bits N A k r i S.other (min (n+1) cut) := by
    simp only [Larger.poolRows,compact,show min (n+1) (min (n+1) cut) = min (n+1) cut by omega]
  rw [eq]
  unfold poolCost Larger.poolRows
  refine segmentOK _ _ _ _ _ ?_ _ _ (min_le_left _ _)
  intro e l
  exact contractOK _ _ _ _ _ _ _ _ _ (fun o a s => h.right o _ _)

#print axioms detailOK
#print axioms poolOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
