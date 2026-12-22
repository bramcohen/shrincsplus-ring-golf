import Uniform2754ChainOrderedProofNativePackedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Ending.Invoice
variable {n : ℕ} {p : Fin 44}

def orders (p : Fin 44) (i : Fin 3) :=
  (degrees p).filter (fun j => bucket p j=i)

def board (n : ℕ) (p : Fin 44) (i : Fin 3) :=
  blockPanel n (orders p i) (levels p)
def poolBoard (n : ℕ) (p : Fin 44) := blockPanel n (degrees p) (levels p)

structure Snapshot (A : Panel) where
  value : Panel
  eq : value=A

def store (A : Panel) (w z : ℕ) (e : w=A.bits ∧ z=A.data) : Snapshot A :=
  ⟨⟨w,z⟩,by rw [e.1,e.2]⟩

structure Caps (n : ℕ) (p : Fin 44) where
  full : ∀ j, Snapshot (board n p j)
  part : Snapshot (poolBoard n p)

macro "freezePanel " a:term:arg : term =>
  `(store $a (pageLiteral (Panel.bits $a)) (pageLiteral (Panel.data $a)) (by decide +kernel))

def makeCaps (n : ℕ) (p : Fin 44) (a : Snapshot (board n p 0))
    (b : Snapshot (board n p 1)) (c : Snapshot (board n p 2)) (r : Snapshot (poolBoard n p)) :
    Caps n p where
  full i := match i with
    | ⟨0,_⟩ => a
    | ⟨1,_⟩ => b
    | ⟨2,_⟩ => c
  part := r

macro "freezeCaps " n:num p:num : term =>
  `(makeCaps $n $p (freezePanel (board $n $p 0)) (freezePanel (board $n $p 1))
     (freezePanel (board $n $p 2)) (freezePanel (poolBoard $n $p)))

def all (H : Caps n p) (w : Window) : TailTable := fun o a c =>
  if w.x+max a c ≤ n then
    ∑ i : Fin 3,
      let f := detailed p (peak p i)
      if ∃ j∈orders p i,j≤picks (shape f n w o a c)
      then Invoice.emit n (H.full i).value f n w o a c else 0
  else 0

def rest (H : Caps n p) (r : ℕ) : TailTable := fun _ a c =>
  emitPool n H.part.value (pooled p) n c (coarseCount n r a c)

theorem allEq (H : Caps n p) (w : Window) : all H w=Invoice.ready n p n w := by
  funext o a c
  simp only [all,Snapshot.eq,board,orders,Invoice.ready,Invoice.gated]

theorem restEq (H : Caps n p) (r : ℕ) : rest H r=readyPool n p n r := by
  funext o a c
  simp only [rest,Snapshot.eq,poolBoard,readyPool]

def late (H : Caps n p) (b : Fin 11) (c u : ℕ) (X : Library 28) (G : Grid) : Sheet where
  kept := fun i w => spent u b.val n c w.k i (Packed.detail u b.val n w) (all H w) X G
  other := fun i k r => spent u b.val n c k i (Packed.pool u b.val n k r) (rest H r) X G

theorem lateEq (H : Caps n p) (b : Fin 11) (c u : ℕ) {X : Library 28} {G : Grid}
    (hc : c<4) (ok : X=sliced c) (eg : G=sheet X) :
    late H b c u X G=Census.readySheet p b c u n := by
  rw [←compactEq p b c u n hc ok eg]
  simp only [late,compact,allEq,restEq]

def early (H : Caps n p) (b : Fin 11) (c u : ℕ) (X : Library 28) : Sheet where
  kept := fun i w => Brief.narrow u b.val n c w.k i (Packed.detail u b.val n w) (all H w) X
  other := fun i k r => Brief.narrow u b.val n c k i (Packed.pool u b.val n k r) (rest H r) X

theorem earlyEq (H : Caps n p) (b : Fin 11) (c u : ℕ) {X : Library 28}
    (hc : c<4) (ok : X=sliced c) :
    early H b c u X=Census.readySheet p b c u n := by
  rw [←Brief.fastEq p b c u n hc ok]
  simp only [early,Brief.fast,allEq,restEq]

set_option maxHeartbeats 200000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 20000000
def probe : Caps 7 34 := freezeCaps 7 34
#print axioms probe
#print axioms lateEq
#print axioms earlyEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
