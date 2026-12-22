import Uniform2754ChainOrderedProofNativeAfter
import Uniform2754ChainOrderedProofNativeFoldCaps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Ending.Invoice
variable {n : ℕ} {p : Fin 44}

def point (H : Caps n p) (s z : ℕ) :=
  emitPool n H.part.value (pooled p) n s z

def encodePool (H : Caps n p) :=
  (List.range (n+1)).foldr (fun s A =>
    ((List.range (n-s+1)).foldr (fun z B =>
      point H s z + (B <<< 512)) 0) + (A <<< (512*(n+1)))) 0

def tab (n A s z : ℕ) := digit 512 A (s*(n+1)+z)

structure Pool (H : Caps n p) where
  data : ℕ
  checked : ∀ s ∈ range (n+1), ∀ z ∈ range (n-s+1), tab n data s z=point H s z

macro "poolCache " h:ident : term =>
  `(Pool.mk (H:=$h) (pageLiteral (encodePool $h)) (by decide +kernel))

variable {H : Caps n p}

def chargePool (P : Pool H) (r : ℕ) : TailTable := fun _ a s =>
  let z := coarseCount n r a s
  if s≤n then tab n P.data s z else point H s z

theorem chargePoolEq (P : Pool H) (r : ℕ) :
    chargePool P r=Invoice.readyPool n p n r := by
  rw [←restEq H r]
  funext o a s
  unfold chargePool
  dsimp only
  split
  · next h =>
    exact P.checked s (mem_range.mpr (by omega)) (coarseCount n r a s)
      (mem_range.mpr (by unfold coarseCount;omega))
  rfl

def pricing (P : Pool H) (d : ℕ) (w : Window) :=
  Census.blend d (lookup H w) (chargePool P (w.x+w.y+w.z))

theorem pricingEq (P : Pool H) (d : ℕ) (w : Window) :
    pricing P d w=Census.selected d n p w := by
  simp only [pricing,lookupEq,allEq,chargePoolEq,Census.selected]

def plain (d : ℕ) (p : Fin 44) (b : Fin 11) (c u n : ℕ) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (Census.selected d n p w) (sliced c w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) (sliced c k i)

theorem plainEq (d : ℕ) (p : Fin 44) (b : Fin 11) (c u n : ℕ) :
    plain d p b c u n = Census.selectedSheet d p b c u n := by
  simp only [plain,tollEq,Census.selectedSheet,lastSheet,Ending.page]

theorem width (d : ℕ) (p : Fin 44) (b : Fin 11) (c u v n : ℕ) (hb : 8 ≤ b.val) :
    Census.selectedSheet d p b c u n = Census.selectedSheet d p b c v n := by
  have hD : den u b.val=den v b.val := by unfold den;split_ifs <;> omega
  have hN : num u b.val=num v b.val := by unfold num;split_ifs <;> omega
  have hO : Packed.old u b.val=Packed.old v b.val := by funext _; exact hN
  rw [←plainEq,←plainEq]
  have same (k : ℕ) (L : List Packed.Pair) (J : TailTable) (A : RateTable 28) :
      toll u b.val n k L J A = toll v b.val n k L J A := by
    unfold toll
    simp only [hD]
  simp only [plain,same,Packed.pool,Packed.detail,hD,hO]
  <;> rfl

def long (P : Pool H) (d : ℕ) (b : Fin 11) (c u : ℕ) (X : Library 28) (G : Grid) : Sheet where
  kept := fun i w => spent u b.val n c w.k i (Packed.detail u b.val n w) (pricing P d w) X G
  other := fun i k r => spent u b.val n c k i (Packed.pool u b.val n k r) (chargePool P r) X G

theorem longEq (P : Pool H) (d : ℕ) (b : Fin 11) (c u : ℕ) {X : Library 28} {G : Grid}
    (hc : c<4) (ok : X=sliced c) (eg : G=sheet X) :
    long P d b c u X G=Census.selectedSheet d p b c u n := by
  rw [eg,ok,←plainEq]
  have eq (k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) :
      spent u b.val n c k i L J (sliced c) (sheet (sliced c)) =
        toll u b.val n k L J (sliced c k i) :=
    (costEq u b.val n c k i L J (sliced c)).trans (Brief.chargeEq u b.val n c k i L J hc)
  simp only [long,plain,pricingEq,chargePoolEq,eq]

def short (P : Pool H) (d : ℕ) (b : Fin 11) (c u : ℕ) (X : Library 28) : Sheet where
  kept := fun i w => Brief.narrow u b.val n c w.k i (Packed.detail u b.val n w) (pricing P d w) X
  other := fun i k r => Brief.narrow u b.val n c k i (Packed.pool u b.val n k r) (chargePool P r) X

theorem shortEq (P : Pool H) (d : ℕ) (b : Fin 11) (c u : ℕ) {X : Library 28}
    (hc : c<4) (ok : X=sliced c) :
    short P d b c u X=Census.selectedSheet d p b c u n := by
  rw [ok,←plainEq]
  simp only [short,plain,pricingEq,chargePoolEq,Brief.narrowEq,
    fun k i L J => Brief.chargeEq u b.val n c k i L J hc]

set_option maxHeartbeats 200000000
def poolSample : Pool probe := poolCache probe
#print axioms poolSample
#print axioms shortEq
#print axioms longEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
