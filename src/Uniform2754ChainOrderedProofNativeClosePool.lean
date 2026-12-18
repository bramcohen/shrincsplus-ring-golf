import Uniform2754ChainOrderedProofNativeTrim
import Uniform2754ChainOrderedProofNativeFused
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}



open Census.Packed
def ends (p : Fin 44) :=
  if p.val<40 then (Census.terms p).image (fun i => i.val+3)
  else Icc 3 (Census.maxDegree p)

def period (p : Fin 44) := if p.val<40 then if p.val<36 then 36 else 40 else 44

theorem boundCount (n : ℕ) (k : Fin 3) (p : Fin 44) (tag : Status → Census.Group)
    (C : Multiset Census.Group) :
    countBill n k p tag C ≤ ∑ d ∈ ends p, Census.amount k p (period p) d tag C := by
  unfold countBill ends period
  split
  · rw [sum_image]
    intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  let s := Icc 3 (min n (Census.maxDegree p))
  have q : (∑ i ∈ s, Census.amount k p 44 i tag C) =
      ∑ i ∈ Icc 3 n,Census.amount k p 44 i tag C := by
    apply sum_subset
    · intro i hi;simp [s] at hi ⊢;omega
    intro i hi ne
    have miss : Census.maxDegree p < i := by simp [s] at hi ne;omega
    unfold Census.amount Census.line
    exact Census.zeroLine (Census.noTerm p i · · miss) _ _ _
  rw [←q]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi;simp [s] at hi ⊢;omega
  exact fun _ _ _ => Census.amountNN ..

def Bundle (B : ℕ) (p : Fin 44) := Census.Packed.pool 28 (ends p) (Census.Packed.price B p)
def Code (T : Census.Group → Census.Tick) (n c r : ℕ) := (stripe n c r).map T
def UpperTicks (p : Fin 44) (b : Fin 11) (T : Census.Group → Census.Tick) :=
  ∀ m∈ends p, let f := Census.tick 2048 ∘ Census.ceilingRates 0 p.val (period p) m (Census.coarse b.val)
      (∀ a, Below (f a) (T a)) ∧ Below (f (4,1)) (T (0,1))

theorem stablePool {W B R r c : ℕ} {T : Census.Group → Census.Tick}
    (hi : n≤28) (b0 : 0<B) (hm : ∀ m∈ends p,m≤28)
    (q : UpperTicks p b T) (cp : c+R≤n) (e : r≤R)
    (cap : (Code T n c R).foldr (Census.Packed.advance 28 1) (Bundle B p 1) < 2^W) :
    countBill n 0 p (Census.coarse b.val) (compressed n c r) ≤
      (Census.Packed.quick 28 28 W (Code T n c R) (Bundle B p (2^W)):ℚ)/(B*2048^n:ℚ) := by
  rw [←stripeEq]
  refine (boundCount ..).trans ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  have len : (Code T n c R).length≤28 := by
    rw [Code,List.length_map,stripeLength cp];exact hi
  have small : c+r≤n := by omega
  have m := poolQuote (p:=p) (k:=0) (u:=2048) (v:=B) (s:=period p) (Census.coarse b.val)
    (stripe n c r) (Code T n c R) hm len
    (fun d hd => stripeLE e cp _ _ (q d hd).1 (q d hd).2) cap
  rw [stripeLength small,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at m
  exact m

theorem stableExit {W B r : ℕ} {T : Census.Group → Census.Tick}
    (lo : 32≤p.val) (hi : n≤28) (b0 : 0<B) (hm : ∀ m∈ends p,m≤28)
    (q : UpperTicks p b T) (uBound : w.x+w.y+w.z≤r)
    (cap : ∀ c R, c+R≤n → (Code T n c R).foldr (Census.Packed.advance 28 1) (Bundle B p 1)<2^W)
    (e : ∀ m a c, c≤n → let R := coarseCount n r a c
         (Census.Packed.quick 28 28 W (Code T n c R) (Bundle B p (2^W)):ℚ)/(B*2048^n:ℚ) ≤ Y m a c) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val)) Y := by
  rw [Census.sharedBill p lo k n]
  apply dominatesCoarse
  intro m a t h v small cond
  have ht : t+h≤n := cond
  have hr : h≤coarseCount n r a t := by
    change h ≤ a-t+w.x+min w.y (n-w.x-a)+w.z at small
    unfold coarseCount
    omega
  have cp : t+coarseCount n r a t≤n := by unfold coarseCount;omega
  exact (stablePool hi b0 hm q cp hr (cap _ _ cp)).trans (e m a t (by omega))
#print axioms stableExit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
