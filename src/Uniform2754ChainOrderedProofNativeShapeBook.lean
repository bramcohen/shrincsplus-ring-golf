import Uniform2754ChainOrderedProofNativeRateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Contacts Paths Finset Batch
open Ending
open Ending.Invoice
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool

def key (n : ℕ) (w : Window) (o : Bool) (a c : ℕ) : Shape :=
  (a,c,w.x,min (w.y+w.z) (n-w.x-max a c),badges w.tx,badges w.ty+badges w.tz,o)

theorem priceEq {n : ℕ} {w v : Window} {o r : Bool} {a c d e : ℕ}
    (p : Fin 44) (h : key n w o a c=key n v r d e) :
    ready n p n w o a c=ready n p n v r d e := by
  simp only [key,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,hx,hy,tx,ty,rfl⟩
  rw [hx] at hy
  unfold Invoice.ready
  apply if_congr
  · rw [hx]
  · apply sum_congr rfl
    intro j _
    unfold Invoice.gated
    apply if_congr
    · simp only [Invoice.shape,hx,hy,tx,ty]
    · simp only [Invoice.emit,hx,hy,tx,ty]
    rfl
  rfl

structure Item (p : Fin 44) (n : ℕ) where
  w : Window
  o : Bool
  a : ℕ
  c : ℕ
  price : ℕ
  checked : ready n p n w o a c=price

structure Price (p : Fin 44) (n : ℕ) where
  z : ℕ
  c : ℕ
  price : ℕ
  checked : emitPool n (blockPanel n (degrees p) (levels p)) (pooled p) n c z=price

structure Book (p : Fin 44) (n : ℕ) where
  fine : Shape → Option (Item p n)
  pooled : ℕ → ℕ → Option (Price p n)

variable {p : Fin 44} {n : ℕ}

def booked (B : Book p n) (w : Window) : TailTable := fun o a c =>
  let k := key n w o a c
  match B.fine k with
  | some b => if k=key n b.w b.o b.a b.c then b.price else ready n p n w o a c
  | none => ready n p n w o a c

theorem bookedEq (B : Book p n) (w : Window) : booked B w=ready n p n w := by
  funext o a c
  unfold booked
  dsimp only
  cases B.fine (key n w o a c) with
  | none => rfl
  | some b =>
    dsimp only
    split
    · next h => exact ((priceEq p h).trans b.checked).symm
    rfl

def reserve (B : Book p n) (r : ℕ) : TailTable := fun o a c =>
  let z := coarseCount n r a c
  match B.pooled z c with
  | some b => if z=b.z ∧ c=b.c then b.price else readyPool n p n r o a c
  | none => readyPool n p n r o a c

theorem reserveEq (B : Book p n) (r : ℕ) : reserve B r=readyPool n p n r := by
  funext o a c
  unfold reserve
  dsimp only
  cases B.pooled (coarseCount n r a c) c with
  | none => rfl
  | some b =>
    dsimp only
    split
    · next h => rw [readyPool,h.1,h.2,b.checked]
    rfl

def page (B : Book p n) (b : Fin 11) (c u : ℕ) (rows : Rows c) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (booked B w) (cache c rows w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (reserve B r) (cache c rows k i)

def pageFrom (B : Book p n) (b : Fin 11) (u : ℕ) (X : Library 28) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (booked B w) (X w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (reserve B r) (X k i)

theorem pageFromEq (B : Book p n) (b : Fin 11) (u c : ℕ) {X : Library 28} (h : X=sliced c) :
    pageFrom B b u X = Census.readySheet p b c u n := by
  rw [←skimEq]
  simp only [pageFrom,skim,bookedEq,reserveEq,h]

theorem pageEq (B : Book p n) (b : Fin 11) (c u : ℕ) (rows : Rows c) :
    page B b c u rows = Census.readySheet p b c u n := by
  rw [←replayEq p b c u n rows]
  simp only [page,replay,bookedEq,reserveEq]
#print axioms pageEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
