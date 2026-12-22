import Uniform2754ChainOrderedProofNativeHeadDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option Elab.async false
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

variable {n : ℕ} {p : Fin 44} {H : Caps n p} {P : Pool H}

def headRun (C : Reverse P) (X : Library 28) (T : Heads) (u b c k : ℕ) (i : Bool)
    (L : List Packed.Pair) (r cap : ℕ) (J : TailTable) :=
  if c≤1 ∧ k+L.length≤n ∧ n≤28 ∧ 0<den u b then
    ∑ a ∈ range (n+1),
      let z := extractFast L n a
      if z=0 then 0 else
        z * (den u b^(n-a) * Packed.bump b n k (headFee C X T c k i r cap J) a 0)
  else Brief.charge u b n c k i L (Census.blend cap J (chargePool P r)) X

theorem headRunEq (C : Reverse P) (X : Library 28) (u b c k : ℕ) (i : Bool)
    (L : List Packed.Pair) (r cap : ℕ) (J : TailTable) :
    headRun C X (headAt X) u b c k i L r cap J =
      Brief.narrow u b n c k i L (Census.blend cap J (chargePool P r)) X := by
  simp only [headRun,Brief.narrow,extractFastEq,Kernel.unpackAt,headFeeEq]

def headSheet (C : Reverse P) (d : ℕ) (b : Fin 11) (c u : ℕ) (X : Library 28) (T : Heads) : Sheet where
  kept := fun i w => headRun C X T u b.val c w.k i (Packed.detail u b.val n w)
    (w.x+w.y+w.z) d (lookup H w)
  other := fun i k r => headRun C X T u b.val c k i (Packed.pool u b.val n k r)
    r 0 (chargePool P r)

theorem headSheetEq (C : Reverse P) (d : ℕ) (b : Fin 11) (c u : ℕ) {X : Library 28} {T : Heads}
    (hc : c<4) (ok : X=sliced c) (eg : T=headAt X) :
    headSheet C d b c u X T=Census.selectedSheet d p b c u n := by
  rw [←shortEq P d b c u hc ok,eg]
  simp only [headSheet,short,headRunEq,zeroCap,pricing]

structure HCell (T : Heads) (k : ℕ) (i : Bool) (e : ℕ) where
  data : ℕ
  checked : ∀ w : Bool, (if w then data >>> 768 else data % (2^768)) = T k i e w

def HCell.read {T : Heads} {k : ℕ} {i : Bool} {e : ℕ} (a : HCell T k i e) (w : Bool) :=
  if w then a.data >>> 768 else a.data % (2^768)

def HCell.auto (T : Heads) (k : ℕ) (i : Bool) (e : ℕ) (x : ℕ)
    (h : ∀ w : Bool, (if w then x >>> 768 else x % (2^768))=T k i e w) : HCell T k i e := ⟨x,h⟩

macro "headCached " t:ident k:num i:term:arg e:num : term =>
  `(HCell.auto $t $k $i $e (pageLiteral ($t $k $i $e false + ($t $k $i $e true <<< 768)))
      (by decide +kernel))

macro "headPair " t:ident k:num e:num : term =>
  `(show ∀ i, HCell $t $k i $e from fun i => match i with
    | false => headCached $t $k false $e
    | true => headCached $t $k true $e)

abbrev HeadBank (T : Heads) := ∀ k i e, Option (HCell T k i e)

def rollBank {T : Heads} (B : HeadBank T) : Heads := fun k i e w =>
  match B k i e with
  | none => T k i e w
  | some z => z.read w

theorem rollBankEq {T : Heads} (B : HeadBank T) : rollBank B=T := by
  funext k i e w
  unfold rollBank
  cases B k i e with
  | none => rfl
  | some z => exact z.checked w

def prevBank {T S : Heads} (B : HeadBank T) (h : T=S) : HeadBank S := fun k i e =>
  (B k i e).map fun x => ⟨x.data, by rw [←h];exact x.checked⟩

#print axioms headSheetEq
#print axioms rollBankEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
