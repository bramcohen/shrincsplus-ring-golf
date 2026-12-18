import Uniform2754ChainOrderedProofNativeHorner
import Uniform2754ChainOrderedProofNativeCompiled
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

theorem detailBound (p : Fin 44) (m a v : ℕ) (hv : v≤4) :
    charge (detailed p m (a,v)) ≤ 2^13 := by
  have hp : 2^(3-lag p) ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) (show 3-lag p≤3 by omega)
  unfold detailed
  dsimp only
  split_ifs <;> first | exact pooledBound _ _ | unfold charge; dsimp only; omega

theorem shapeBound (p : Fin 44) (m n : ℕ) (w : Window) (o : Bool) (a c : ℕ) :
    ∀ t∈shape (detailed p m) n w o a c, charge t≤2^13 := by
  intro t h
  simp only [shape,strip,List.mem_append,List.mem_replicate] at h
  rcases h with (((⟨_,rfl⟩|⟨_,rfl⟩)|((⟨_,rfl⟩|⟨_,rfl⟩)|((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)))|⟨_,rfl⟩) <;>
    exact detailBound _ _ _ _ (by decide)

structure Panel where
  bits : ℕ
  data : ℕ

def panel (M : Finset ℕ) (T : Matrix) : Panel :=
  let W := (Census.Packed.assemble 28 M T 1).log2 + 1 + 13*28
  ⟨W,Census.Packed.assemble 28 M T (2^W)⟩

def Panel.run (A : Panel) (L : List Tick) := quick 28 28 A.bits L A.data

theorem panelEq (M : Finset ℕ) (T : Matrix) (L : List Tick)
    (hm : ∀ j∈M,j≤28) (len : L.length≤28) (ok : ∀ t∈L,charge t≤2^13) :
    (panel M T).run L = accelerated M T L := by
  rw [acceleratedEq M T L hm]
  simp only [Panel.run,panel,Census.Packed.assembleEq]
  apply fusedQuick T L hm len
  refine lt_of_lt_of_le (radixCap _ _ ok) ?_
  apply Nat.pow_le_pow_right (by decide)
  omega

def shared (p : Fin 44) (n : ℕ) (w : Window) : TailTable := fun o a c =>
  ∑ i : Fin 3, (panel ((degrees p).filter (fun j => bucket p j=i)) (cached p)).run
    (shape (detailed p (peak p i)) n w o a c)

def common (p : Fin 44) (n r : ℕ) : TailTable := fun _ a c =>
  (panel (degrees p) (cached p)).run (Code (pooled p) n c (coarseCount n r a c))

theorem sharedEq (H : Cert p b) (n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) (hi : n≤28) : shared p n w o a c=fine n w p o a c := by
  rw [←H.fastEq,←batchEq H (cachedOk p H.lo) n w o a c h hi]
  refine sum_congr rfl fun i _ => panelEq _ _ _ ?_ ?_ (shapeBound _ _ _ _ _ _ _)
  · intro j hj
    apply H.degree
    rw [degreeEq]
    exact (mem_filter.mp hj).1
  · rw [shapeLen _ _ _ _ _ _ h];exact hi

theorem commonEq (H : Cert p b) (n r : ℕ) : common p n r=packed n r p := by
  rw [←jobEq H (cachedOk p H.lo)]
  funext o a c
  simp only [common,Panel.run,panel,Census.Packed.assembleEq,job]
#print axioms sharedEq
#print axioms commonEq
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
