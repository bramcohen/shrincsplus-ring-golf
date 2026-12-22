import Uniform2754ChainOrderedProofNativeCapsule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Ending.Invoice Census.Moments
open Census (Tick Group)
variable {n : ℕ} {p : Fin 44}

def force (n : ℕ) (f : ℕ → ℕ) := reduceNat n f

theorem forceEq (n : ℕ) (f : ℕ → ℕ) : force n f=f n := by
  unfold force reduceNat
  rw [Nat.add_comm 1]

theorem catCount (L R : List Tick) : picks (L++R) = picks L+picks R := by
  induction L with
  | nil => simp [picks]
  | cons t L ih => simp only [List.cons_append,picks,ih,add_assoc]

def mass (t : Tick) (m : ℕ) := if t.select=0 then 0 else m

theorem sameCount (m : ℕ) (t : Tick) : picks (List.replicate m t)=mass t m := by
  induction m with
  | zero => simp [picks,mass]
  | succ m ih =>
    rw [List.replicate_succ,picks,ih]
    unfold mass
    split_ifs <;> omega

def amount (f : Group → Tick) (g m r : ℕ) :=
  mass (f (g,4)) (min m r) + mass (f (g,1)) (m-r)

def bill (n : ℕ) (f : Group → Tick) (A : Panel) (x v t u a c h : ℕ) :=
  let k := n-x-max a c-v
  let z := pulse n A.bits (f (5,1)) c A.data
  let y := pulse n A.bits (f (4,1)) k z
  let b := taps n A.bits f 2 v u y
  let r := taps n A.bits f 1 x t b
  strike n A (taps n A.bits f 0 (a-c) h r)

def count (n : ℕ) (f : Group → Tick) (x v t u a c h : ℕ) :=
  amount f 0 (a-c) h + (amount f 1 x t + (amount f 2 v u + mass (f (4,1)) (n-x-max a c-v))) +
    mass (f (5,1)) c

def quote (H : Caps n p) (x v t u a c h : ℕ) :=
  ∑ i : Fin 3, let f := detailed p (peak p i)
    if ∃ j∈orders p i,j≤count n f x v t u a c h
    then bill n f (H.full i).value x v t u a c h else 0

def lookup (H : Caps n p) (w : Window) : TailTable := fun o a c =>
  if w.x+max a c ≤ n then
    force w.x fun x => force (min (w.y+w.z) (n-x-max a c)) fun v =>
    force (badges w.tx) fun t => force (badges w.ty+badges w.tz) fun u =>
    force a fun d => force c fun s => force (if o then 1 else 0) fun h =>
      quote H x v t u d s h
  else 0

theorem lookupEq (H : Caps n p) (w : Window) : lookup H w=all H w := by
  funext o a c
  simp only [lookup,forceEq,quote,all,count,amount,bill,shape,strip,catCount,sameCount,Invoice.emit]
  apply if_congr Iff.rfl _ rfl
  refine sum_congr rfl fun i _ => ?_
  exact if_congr Iff.rfl rfl rfl

def poolLookup (H : Caps n p) (r : ℕ) : TailTable := fun _ a c =>
  force (coarseCount n r a c) fun m => force c fun s =>
    emitPool n H.part.value (pooled p) n s m

theorem poolLookupEq (H : Caps n p) (r : ℕ) : poolLookup H r=rest H r := by
  funext o a c
  simp only [poolLookup,rest,forceEq]

def hot (H : Caps n p) (b : Fin 11) (c u : ℕ) (X : Library 28) (G : Grid) : Sheet where
  kept := fun i w => spent u b.val n c w.k i (Packed.detail u b.val n w) (lookup H w) X G
  other := fun i k r => spent u b.val n c k i (Packed.pool u b.val n k r) (poolLookup H r) X G

theorem hotEq (H : Caps n p) (b : Fin 11) (c u : ℕ) {X : Library 28} {G : Grid}
    (hc : c<4) (ok : X=sliced c) (eg : G=sheet X) :
    hot H b c u X G=Census.readySheet p b c u n := by
  rw [←lateEq H b c u hc ok eg]
  simp only [hot,late,lookupEq,poolLookupEq]

def quickHead (H : Caps n p) (b : Fin 11) (c u : ℕ) (X : Library 28) : Sheet where
  kept := fun i w => Brief.narrow u b.val n c w.k i (Packed.detail u b.val n w) (lookup H w) X
  other := fun i k r => Brief.narrow u b.val n c k i (Packed.pool u b.val n k r) (poolLookup H r) X

theorem quickHeadEq (H : Caps n p) (b : Fin 11) (c u : ℕ) {X : Library 28}
    (hc : c<4) (ok : X=sliced c) :
    quickHead H b c u X=Census.readySheet p b c u n := by
  rw [←earlyEq H b c u hc ok]
  simp only [quickHead,early,lookupEq,poolLookupEq]
#print axioms quickHeadEq
#print axioms hotEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
