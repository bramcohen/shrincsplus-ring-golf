import Uniform2754ChainOrderedProofNativeProviders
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

namespace Invoice
open Census (Group Tick)


/-- The only breakpoints in the detailed rate schedule. -/
def bucket (p : Fin 44) (m : ℕ) : Fin 3 := if m≤2+lag p then 0 else if m≤6+lag p then 1 else 2
def peak (p : Fin 44) (i : Fin 3) : ℕ := if i=0 then 2+lag p else if i=1 then 6+lag p else 28

theorem crown (H : Cert p b) (j : ℕ) : detailed p (peak p (bucket p j)) = detailed p j := by
  have gl := H.lagBound
  funext a
  by_cases h : j≤2+lag p
  · simp only [bucket,peak,if_pos h,if_true,detailed,if_neg (show ¬7+lag p ≤ j by omega),if_neg (show ¬3+lag p ≤ j by omega),
      if_neg (show ¬7+lag p ≤ 2+lag p by omega),if_neg (show ¬3+lag p ≤ 2+lag p by omega)]
  by_cases l : j≤6+lag p
  · simp only [bucket,peak,if_neg h,if_pos l,if_true,if_neg (show (1:Fin 3)≠0 by decide),detailed,
      if_neg (show ¬7+lag p ≤ j by omega),if_pos (show 3+lag p ≤ j by omega),
      if_neg (show ¬7+lag p ≤ 6+lag p by omega),if_pos (show 3+lag p ≤ 6+lag p by omega)]
  simp only [bucket,peak,if_neg h,if_neg l,if_neg (show (2:Fin 3)≠0 by decide),if_neg (show (2:Fin 3)≠1 by decide),
    detailed,if_pos (show 7+lag p ≤ j by omega),if_pos (show 3+lag p ≤ j by omega),
    if_pos (show 7+lag p ≤ 28 by omega),if_pos (show 3+lag p ≤ 28 by omega)]

def accelerated (M : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) (L : List Tick) :=
  let N := max 28 L.length
  let W := (L.foldr (Census.Packed.advance N 1) (pool N M T 1)).log2+1
  quick N N W L (pool N M T (2^W))

theorem acceleratedEq (M : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ) (L : List Tick)
    (h : ∀ m∈M,m≤28) :
    accelerated M T L = ∑ m∈M, Census.tickRun (T m) L m 0 0 :=
  fusedQuick T L (fun i hi => (h i hi).trans (le_max_left ..)) (le_max_right ..) Nat.lt_log2_self

def slab (p : Fin 44) (i : Fin 3) := (ends p).filter (fun j => bucket p j=i)
def fastFine (n : ℕ) (w : Window) (p : Fin 44) : TailTable := fun o a c =>
  ∑ i : Fin 3, accelerated (slab p i) (Census.Packed.price (2^72) p)
    (shape (detailed p (peak p i)) n w o a c)

theorem Cert.fastEq (H : Cert p b) (n : ℕ) (w : Window) :
    fastFine n w p=fine n w p := by
  funext o a c
  unfold fastFine fine
  let cost (i : Fin 3) (j : ℕ) := Census.tickRun (Census.Packed.price (2^72) p j)
    (shape (detailed p (peak p i)) n w o a c) j 0 0
  trans ∑ i : Fin 3, ∑ j∈ends p, if bucket p j=i then cost i j else 0
  · refine sum_congr rfl fun i _ => ?_
    rw [acceleratedEq (slab p i) _ _ (fun j hj => H.degree j (mem_filter.mp hj).1)]
    simp only [slab,sum_filter,cost]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [cost,Finset.sum_ite_eq,mem_univ,if_true,crown H j]
  
theorem Cert.fastBill (H : Cert p b) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val true))
      (bill (fastFine n w p) (denominator n)) := by
  rw [H.fastEq];exact H.fineBill
#print axioms Cert.fastBill
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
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

namespace Invoice
open Census (Group Tick)


def degrees (p : Fin 44) : Finset ℕ :=
  if p.val<40 then Icc 3 (if p.val≤35 then min 10 (43-p.val) else 10)
  else Icc 3 (Census.maxDegree p)

theorem degreeEq (p : Fin 44) : ends p=degrees p := by
  unfold ends degrees
  by_cases h : p.val < 40
  · rw [if_pos h,if_pos h]
    ext m
    rw [mem_image,mem_Icc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have q := (mem_filter.mp hi).2
      unfold Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ordered at q
      exact ⟨by omega,q.resolve_left (by omega)⟩
    · rintro ⟨hl,hu⟩
      have hh : m ≤ 10 := by split_ifs at hu <;> omega
      let i : Fin 9 := ⟨m-3,by omega⟩
      have eq : i.val+3=m := by dsimp [i];omega
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inr ?_⟩,eq⟩
      rw [eq];exact hu
  · rw [if_neg h,if_neg h]

abbrev Matrix := ℕ → ℕ → ℕ → ℕ

def Audited (p : Fin 44) (M : Matrix) :=
    ∀ j∈degrees p, ∀ a r, j+a+r≤28 → M j a r=Census.Packed.price (2^72) p j a r

theorem auditPool (H : Cert p b) {M : Matrix} (ok : Audited p M) {S : Finset ℕ}
    (sub : S⊆degrees p) (B : ℕ) :
    pool 28 S M B=pool 28 S (Census.Packed.price (2^72) p) B := by
  unfold pool
  refine sum_congr rfl fun j hj => ?_
  congr 1
  unfold packedEnd
  refine sum_congr rfl fun a ha => sum_congr rfl fun r hr => ?_
  by_cases h : j≤28
  · have a0 := mem_range.mp ha
    have r0 := mem_range.mp hr
    rw [ok j (sub hj) a r (by omega)]
  · exact (h (H.degree j (by rw [degreeEq];exact sub hj))).elim

def job (p : Fin 44) (M : Matrix) (n r : ℕ) : TailTable := fun _ a c =>
  let N := 28
  let W := (pool N (degrees p) M 1).log2 + 1 + 13*28
  quick N N W (Code (pooled p) n c (coarseCount n r a c)) (pool N (degrees p) M (2^W))

theorem jobEq (H : Cert p b) {M : Matrix} (ok : Audited p M) (n r : ℕ) : job p M n r=packed n r p := by
  funext o a c
  simp only [job,packed,width,Bundle,degreeEq,auditPool H ok (Finset.Subset.refl _)]

def batch (M : Matrix) (p : Fin 44) (n : ℕ) (w : Window) : TailTable := fun o a c =>
  ∑ i : Fin 3, accelerated ((degrees p).filter (fun j => bucket p j=i)) M
    (shape (detailed p (peak p i)) n w o a c)

theorem shapeLen (f : Group → Tick) (n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) : (shape f n w o a c).length=n := by
  simp only [shape,strip,List.length_append,List.length_replicate]
  omega

theorem batchEq (H : Cert p b) {M : Matrix} (ok : Audited p M) (n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) (hi : n≤28) : batch M p n w o a c=fastFine n w p o a c := by
  refine sum_congr rfl fun i _ => ?_
  have h0 := auditPool H ok (filter_subset (fun j => bucket p j=i) (degrees p))
  simp only [accelerated,slab,degreeEq,shapeLen _ _ _ _ _ _ h,max_eq_left hi,h0]

#print axioms jobEq
#print axioms batchEq
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
