import Uniform2754ChainOrderedProofNativePulse
import Uniform2754ChainOrderedProofNativeExtended
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {p : Fin 44} {b : Fin 11}
open Census.Packed
namespace Invoice
open Census (Group Tick)



def gated (N : ℕ) (M : Finset ℕ) (T : Matrix) (f : Group → Tick)
    (n : ℕ) (w : Window) (o : Bool) (a c : ℕ) :=
  if ∃ j∈M,j≤picks (shape f n w o a c)
  then emit N (blockPanel N M T) f n w o a c else 0

theorem gatedEq (N : ℕ) (M : Finset ℕ) (T : Matrix) (f : Group → Tick)
    (n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (hm : ∀ j∈M,j≤28) (h : w.x+max a c ≤ n) (hi : n≤N) (top : N≤28)
    (ok : ∀ t∈shape f n w o a c,charge t≤2^13) :
    gated N M T f n w o a c = readAt N (blockPanel N M T) (shape f n w o a c) := by
  unfold gated
  split
  · exact emitEq .. 
  · next he =>
    exact (skipPrice N M T _ hm (by rw [shapeLen _ _ _ _ _ _ h];exact hi) top ok he).symm

def ready (N : ℕ) (p : Fin 44) (n : ℕ) (w : Window) : TailTable := fun o a c =>
  if w.x + max a c ≤ n then
    ∑ i : Fin 3, gated N ((degrees p).filter (fun j => bucket p j=i)) (levels p)
      (detailed p (peak p i)) n w o a c
  else 0

def readyPool (N : ℕ) (p : Fin 44) (n r : ℕ) : TailTable := fun _ a c =>
  emitPool N (blockPanel N (degrees p) (levels p)) (pooled p) n c (coarseCount n r a c)

theorem readyEq (H : Cert p b) (N n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) (hi : n≤N) (top : N≤28) :
    ready N p n w o a c=fine n w p o a c := by
  rw [←tableEq H N n w o a c h hi top,ready,if_pos h]
  refine sum_congr rfl fun i _ => gatedEq N _ _ _ _ _ _ _ _ ?_ h hi top (shapeBound _ _ _ _ _ _ _)
  intro j hj
  apply H.degree
  rw [degreeEq]
  exact (mem_filter.mp hj).1

theorem readyPoolEq (N n r : ℕ) : readyPool N p n r=poolAt N p n r := by
  funext o a c
  exact emitPoolEq ..

variable {N n u : ℕ} {w : Window} {k : Fin 3}
theorem Cert.readyBill (H : Cert p b) (hi : n≤N) (top : N≤28) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val true))
      (bill (ready N p n w) (denominator n)) := by
  intro g tr f m l x pos
  obtain ⟨s,t,S,_⟩ := histogram (tally tr x pos) true
  have ht := totals S
  have hc := S.center
  have hx := S.x
  have hy := S.y
  simp only [Single.projectedWindow] at hc hx hy
  have cap : w.x + max (engaged (picked x)).card (stays (picked x)) ≤ n := by omega
  simp only [bill,flagged,readyEq H N n w _ _ _ cap hi top]
  exact H.fineBill (k:=k) g tr f m l x pos

theorem Cert.readyPoolBill (H : Cert p b) (hi : n≤N) (top : N≤28) {r : ℕ}
    (hw : w.x+w.y+w.z≤r) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val))
      (bill (readyPool N p n r) (denominator n)) := by
  rw [readyPoolEq]
  exact H.poolBill hi top hw

#print axioms Cert.readyBill
#print axioms Cert.readyPoolBill
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
