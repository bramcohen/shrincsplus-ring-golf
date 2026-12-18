import Uniform2754ChainOrderedProofNativeCapped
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


open Census.Moments

def repeatTick (N W : ℕ) (t : Tick) (z : ℕ) : ℕ → ℕ
  | 0 => z
  | r+1 => sparse N W t (repeatTick N W t z r)

def pulse (N W : ℕ) (t : Tick) (k z : ℕ) :=
  reduceNat z fun seed => reduceNat k (repeatTick N W t seed)

theorem pulseEq (N W : ℕ) (t : Tick) (k z : ℕ) :
    pulse N W t k z = (List.replicate k t).foldr (sparse N W) z := by
  have fn (i : ℕ) (f : ℕ → ℕ) : reduceNat i f = f i := by
    unfold reduceNat
    rw [Nat.add_comm 1]
  rw [pulse,fn,fn]
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatTick,List.replicate_succ,List.foldr_cons,ih]

def taps (N W : ℕ) (f : Group → Tick) (i d k z : ℕ) :=
  pulse N W (f (i,4)) (min d k) (pulse N W (f (i,1)) (d-k) z)

theorem tapsEq (N W : ℕ) (f : Group → Tick) (i d k z : ℕ) :
    taps N W f i d k z = (strip f i d k).foldr (sparse N W) z := by
  simp only [taps,pulseEq,strip,List.foldr_append]

def strike (N : ℕ) (A : Panel) (Z : ℕ) :=
  (Z >>> (A.bits * ix N N 0 0 0)) % 2^A.bits

def emit (N : ℕ) (A : Panel) (f : Group → Tick) (n : ℕ) (w : Window) (o : Bool) (a c : ℕ) :=
  let z := min (w.y+w.z) (n-w.x-(max a c))
  let t0 := pulse N A.bits (f (5,1)) c A.data
  let t1 := pulse N A.bits (f (4,1)) (n-w.x-(max a c)-z) t0
  let t2 := taps N A.bits f 2 z (badges w.ty + badges w.tz) t1
  let t3 := taps N A.bits f 1 w.x (badges w.tx) t2
  strike N A (taps N A.bits f 0 (a-c) (if o then 1 else 0) t3)

theorem emitEq (N : ℕ) (A : Panel) (f : Group → Tick) (n : ℕ) (w : Window) (o : Bool) (a c : ℕ) :
    emit N A f n w o a c = readAt N A (shape f n w o a c) := by
  simp only [emit,readAt,quick,strike,tapsEq,pulseEq,shape,List.foldr_append]

def emitPool (N : ℕ) (A : Panel) (f : Group → Tick) (n c r : ℕ) :=
  let t0 := pulse N A.bits (f (4,1)) (n-c-r) A.data
  let t1 := pulse N A.bits (f (0,1)) r t0
  strike N A (pulse N A.bits (f (5,1)) c t1)

theorem emitPoolEq (N : ℕ) (A : Panel) (f : Group → Tick) (n c r : ℕ) :
    emitPool N A f n c r = readAt N A (Code f n c r) := by
  simp only [emitPool,readAt,quick,strike,pulseEq,Code,stripe,List.map_append,List.map_replicate,
    List.foldr_append]

def picks : List Tick → ℕ
  | [] => 0
  | t::L => (if t.select=0 then 0 else 1) + picks L

theorem missingTick (T : ℕ → ℕ → ℕ) (L : List Tick) (m a r : ℕ)
    (h : picks L < m) : Census.tickRun T L m a r=0 := by
  induction L generalizing m a r with
  | nil => rw [picks] at h; simp [Census.tickRun,show m≠0 by omega]
  | cons t L ih =>
    rw [picks] at h
    have hm : picks L < m := by omega
    change Census.tickStep t (Census.tickRun T L) m a r = _
    simp only [Census.tickStep,ih m a r hm,ih m a (r+1) hm,ih m (a+1) r hm,
      if_neg (show m≠0 by omega),mul_zero,zero_add]
    by_cases hs : t.select=0
    · rw [hs,zero_mul]
    rw [if_neg hs] at h
    rw [ih (m-1) a r (by omega),mul_zero]

theorem skipPrice (N : ℕ) (M : Finset ℕ) (T : Matrix) (L : List Tick)
    (hm : ∀ j∈M,j≤28) (len : L.length≤N) (top : N≤28) (ok : ∀ t∈L,charge t≤2^13)
    (empty : ¬ ∃ j∈M,j≤picks L) :
    readAt N (blockPanel N M T) L = 0 := by
  rw [readAtEq N M T L hm len top ok,panelEq M T L hm (len.trans top) ok,acceleratedEq M T L hm]
  exact sum_eq_zero fun j hj => missingTick (T j) L j 0 0
    (lt_of_not_ge fun h => empty ⟨j,hj,h⟩)

#print axioms skipPrice
#print axioms emitPoolEq
#print axioms emitEq
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
