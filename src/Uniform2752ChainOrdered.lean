import Uniform2754ChainOrderedProofNativeShapeBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Contacts Paths Finset Batch
open Ending
open Ending.Invoice
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
set_option autoImplicit false

structure StripKey where
  newSize : ℕ
  live : ℕ
  young : ℕ
  old : ℕ
  first : ℕ
  second : ℕ
  third : ℕ
  deriving DecidableEq

def compactKey (n : ℕ) (w : Window) (o : Bool) (a c : ℕ) : StripKey :=
  let z := min (w.y+w.z) (n-w.x-max a c)
  ⟨a-c,c,w.x,z,min (a-c) (if o then 1 else 0),
   min w.x (badges w.tx),min z (badges w.ty + badges w.tz)⟩

def expandKey (f : Census.Group → Census.Tick) (n : ℕ) (k : StripKey) :=
  strip f 0 k.newSize k.first ++
    (strip f 1 k.young k.second ++
      (strip f 2 k.old k.third ++
        List.replicate (n-k.young-(k.newSize+k.live)-k.old) (f (4,1)))) ++
    List.replicate k.live (f (5,1))

theorem strip_cap (f : Census.Group → Census.Tick) (i d k : ℕ) :
    strip f i d (min d k) = strip f i d k := by
  unfold strip
  rw [show min d (min d k) = min d k by omega, show d - min d k = d - k by omega]

theorem expand_shape (f : Census.Group → Census.Tick) (n : ℕ) (w : Window)
    (o : Bool) (a c : ℕ) :
    expandKey f n (compactKey n w o a c) = Invoice.shape f n w o a c := by
  simp only [expandKey, compactKey, Invoice.shape, strip_cap,
    show a-c+c = max a c by omega]

theorem compact_price {n : ℕ} {w v : Window} {o r : Bool} {a c d e : ℕ}
    (p : Fin 44) (h : compactKey n w o a c = compactKey n v r d e) :
    ready n p n w o a c = ready n p n v r d e := by
  have guard := congrArg (fun k : StripKey => k.young + (k.newSize + k.live)) h
  simp only [compactKey, show a-c+c = max a c by omega,
    show d-e+e = max d e by omega] at guard
  have shapes (f : Census.Group → Census.Tick) :
      Invoice.shape f n w o a c = Invoice.shape f n v r d e := by
    rw [← expand_shape, ← expand_shape, h]
  unfold Invoice.ready
  apply if_congr
  · rw [guard]
  · refine sum_congr rfl fun j _ => ?_
    simp only [Invoice.gated, Invoice.emitEq, shapes]
  · rfl

structure CompactBook (p : Fin 44) (n : ℕ) where
  fine : StripKey → Option (Item p n)
  pooled : ℕ → ℕ → Option (Price p n)

variable {p : Fin 44} {n : ℕ}

def compactBooked (B : CompactBook p n) (w : Window) : TailTable := fun o a c =>
  let k := compactKey n w o a c
  match B.fine k with
  | some b => if k = compactKey n b.w b.o b.a b.c then b.price else ready n p n w o a c
  | none => ready n p n w o a c

theorem compactBooked_eq (B : CompactBook p n) (w : Window) :
    compactBooked B w = ready n p n w := by
  funext o a c
  unfold compactBooked
  dsimp only
  cases B.fine (compactKey n w o a c) with
  | none => rfl
  | some b =>
    dsimp only
    split
    · next same => exact ((compact_price p same).trans b.checked).symm
    · rfl

#print axioms strip_cap
#print axioms expand_shape
#print axioms compact_price
#print axioms compactBooked_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
