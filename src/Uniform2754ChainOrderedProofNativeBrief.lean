import Uniform2754ChainOrderedProofNativeShapeBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Brief
open Contacts Paths Finset Batch
open Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open _root_.Alias29.CDF
open _root_.Alias29 RapidRank
open _root_.Alias29.Radix

theorem absent (c : ℕ) (hc : c<4) (k e l : ℕ) (i flag neg : Bool) (s : ℕ) (h : k+e+l<s) :
    digit (pair 8 c k e l i flag) neg s = 0 := by
  let p := fun j : Bool => if j then l else e
  have eq : unsigned 8 c 0 k i p flag neg = pair 8 c k e l i flag neg := by
    funext x
    exact sumBits 8 c 0 k p x i flag neg (by decide) hc
  have bound := unsignedDegree 8 c 0 k i p flag neg
  rw [eq] at bound
  have hsize : populationSize k p=k+e+l := by simp [p,populationSize]
  rw [hsize] at bound
  have hi : pair 8 c k e l i flag neg 1 < size (pair 8 c k e l i flag) := by
    unfold size;cases neg <;> omega
  have m := packLimit _ bound hi
  rw [digit,Kernel.unpackAt,Nat.div_eq_of_lt (m.trans_le (Nat.pow_le_pow_right (by omega) h)),Nat.zero_mod]



theorem vanish (c : ℕ) (hc : c<4) (k e l : ℕ) (i f : Bool) (s : Fin 29) (h : k+e+l<s.val) :
    sliced c k i e l f s=0 := by
  rw [←slicedEq 8 c (by decide) hc,library,Ending.valueAt,absent c hc k e l i f false s.val h,
    Nat.zero_sub]

def slot (J : TailTable) (A : RateTable 28) (k e l : ℕ) (o : Bool) (s : ℕ) :=
  if hs : s<29 then
    let m := A e l o ⟨s,hs⟩
    if m=0 then 0 else m*J o (k+e+l) s
  else 0

def fee (J : TailTable) (X : Library 28) (c k : ℕ) (i : Bool) (e l : ℕ) :=
  if c≤1 ∧ 0<l ∧ k+e+l≤28 then 0 else
    ∑ o, ∑ s∈range (min 29 (k+e+l+1)), slot J (X k i) k e l o s

theorem feeEq (J : TailTable) (c : ℕ) (hc : c<4) (k : ℕ) (i : Bool) :
    fee J (sliced c) c k i=dot J (sliced c k i) k := by
  funext e l
  unfold fee
  split
  · next h =>
    have z (f : Bool) (s : Fin 29) : sliced c k i e l f s=0 := by
      have hh : c=0 ∨ c=1 := by omega
      rcases hh with rfl|rfl <;> simp [Ending.sliced,h.2.2,show l≠0 by omega]
    simp [dot,z]
  unfold dot
  apply sum_congr rfl
  intro o _
  trans ∑ s∈range 29, slot J (sliced c k i) k e l o s
  · apply sum_subset (range_mono (min_le_left _ _))
    intro s hs hx
    have hh : s<29 := mem_range.mp hs
    have hh' : k+e+l<s := by rw [mem_range] at hx; omega
    simp [slot,hh,vanish c hc k e l i o ⟨s,hh⟩ hh']
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro s _
  simp only [slot,dif_pos s.isLt]

def charge (u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) (X : Library 28) :=
  let R := Packed.base L
  let Z := Packed.packed L n
  ∑ v∈range ((n+1)^2),
    let a := v%(n+1)
    let t := v/(n+1)
    let z := Z/R^v%R
    if z=0 then 0 else z * (if a+t ≤ n then
      den u b^(n-(a+t))*Packed.bump b n k (fee J X c k i) a t else 0)

theorem chargeEq (u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) (hc : c<4) :
    charge u b n c k i L J (sliced c) = toll u b n k L J (sliced c k i) := by
  simp only [charge,feeEq J c hc,toll]

def view (p : Fin 44) (b : Fin 11) (c u n : ℕ) (L : Library 28) : Sheet where
  kept := fun i w => charge u b.val n c w.k i (Packed.detail u b.val n w)
    (Invoice.ready n p n w) L
  other := fun i k r => charge u b.val n c k i (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) L

theorem viewEq (p : Fin 44) (b : Fin 11) (c u n : ℕ) {L : Library 28}
    (hc : c<4) (ok : L=sliced c) : view p b c u n L = Census.readySheet p b c u n := by
  rw [←skimEq]
  simp only [view,skim,ok,fun k i xs J => chargeEq u b.val n c k i xs J hc]
#print axioms viewEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Brief
