import Uniform2754ChainOrderedProofNativeShared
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


theorem tickZero (T : ℕ → ℕ → ℕ) (L : List Tick) (m a r : ℕ)
    (h : L.length < m) : Census.tickRun T L m a r=0 := by
  induction L generalizing m a r with
  | nil => simp [Census.tickRun,show m≠0 by omega]
  | cons t L ih =>
    rw [List.length_cons] at h
    change Census.tickStep t (Census.tickRun T L) m a r = _
    simp only [Census.tickStep,ih m a r (by omega),ih m a (r+1) (by omega),
      ih m (a+1) r (by omega),ih (m-1) a r (by omega),mul_zero,add_zero,ite_self]

def blockPanel (N : ℕ) (M : Finset ℕ) (T : Matrix) : Panel :=
  let S := M.filter (fun m => m≤N)
  let W := (Census.Packed.assemble N S T 1).log2 + 1 + 13*N
  ⟨W,Census.Packed.assemble N S T (2^W)⟩

def readAt (N : ℕ) (A : Panel) (L : List Tick) := quick N N A.bits L A.data

theorem readAtEq (N : ℕ) (M : Finset ℕ) (T : Matrix) (L : List Tick)
    (hm : ∀ j∈M,j≤28) (len : L.length≤N) (top : N≤28) (ok : ∀ t∈L,charge t≤2^13) :
    readAt N (blockPanel N M T) L = (panel M T).run L := by
  rw [panelEq M T L hm (len.trans top) ok,acceleratedEq M T L hm]
  simp only [readAt,blockPanel,Census.Packed.assembleEq]
  have eq : Census.Packed.advance N 1 = Census.Packed.advance 28 1 := by
    funext t z
    simp only [Census.Packed.advance,one_pow]
  rw [fusedQuick]
  · apply sum_subset (filter_subset _ _)
    intro j hj hn
    apply tickZero
    simp only [mem_filter,hj,true_and,not_le] at hn
    omega
  · exact fun j hj => (mem_filter.mp hj).2
  · exact len
  · rw [eq]
    refine lt_of_lt_of_le (radixCap _ _ ok) ?_
    apply Nat.pow_le_pow_right (by decide)
    omega

def narrow (N : ℕ) (p : Fin 44) (n : ℕ) (w : Window) : TailTable := fun o a c =>
  ∑ i : Fin 3, readAt N (blockPanel N ((degrees p).filter (fun j => bucket p j=i)) (cached p))
    (shape (detailed p (peak p i)) n w o a c)

def joined (N : ℕ) (p : Fin 44) (n r : ℕ) : TailTable := fun _ a c =>
  readAt N (blockPanel N (degrees p) (cached p)) (Code (pooled p) n c (coarseCount n r a c))

theorem narrowEq (H : Cert p b) (N n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) (hi : n≤N) (top : N≤28) :
    narrow N p n w o a c=fine n w p o a c := by
  rw [←sharedEq H n w o a c h (hi.trans top)]
  refine sum_congr rfl fun i _ => readAtEq N _ _ _ ?_ ?_ top (shapeBound _ _ _ _ _ _ _)
  · intro j hj
    apply H.degree
    rw [degreeEq]
    exact (mem_filter.mp hj).1
  · rw [shapeLen _ _ _ _ _ _ h];exact hi

theorem joinedEq (H : Cert p b) (N n r : ℕ) (o : Bool) (a c : ℕ)
    (h : c≤n) (hi : n≤N) (top : N≤28) : joined N p n r o a c=packed n r p o a c := by
  rw [←commonEq H]
  refine readAtEq N _ _ _ ?hm ?len top ?ok
  case ok =>
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact pooledBound p x
  case hm =>
    intro j hj
    apply H.degree
    rw [degreeEq]
    exact hj
  case len =>
    unfold Code
    rw [List.length_map,stripeLength (by unfold coarseCount;omega)]
    exact hi

#print axioms narrowEq
#print axioms joinedEq
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
