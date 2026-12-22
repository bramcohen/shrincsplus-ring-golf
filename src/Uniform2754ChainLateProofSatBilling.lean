import Uniform2754ChainLateProofSatInvoice
import Uniform2754ChainOrderedProofNativeCeiling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch Sparse
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace Billing

def sumFour (F : Fin 4 → Cell) : Cell :=
  if ∀ c, (F c).isSome = true then some (∑ c, (F c).getD 0) else none

theorem sumFourOK {F : Fin 4 → Cell} {G : Fin 4 → ℕ}
    (h : ∀ c, Sound (F c) (G c)) : Sound (sumFour F) (∑ c, G c) := by
  intro t ht
  unfold sumFour at ht
  split at ht
  · rename_i all
    rw [← Option.some.inj ht]
    refine sum_congr rfl fun c _ => ?_
    have hc := all c
    cases eq : F c with
    | none => simp [eq] at hc
    | some v => exact h c v eq
  contradiction

def totals (T : Fin 4 → Sheet) : Sheet where
  kept i w := ∑ c, (T c).kept i w
  other i k r := ∑ c, (T c).other i k r

def combine (P : Fin 4 → PartialPage) : PartialPage where
  kept i w := sumFour (fun c => (P c).kept i w)
  other i k r := sumFour (fun c => (P c).other i k r)

theorem combineOK {P : Fin 4 → PartialPage} {T : Fin 4 → Sheet}
    (checks : ∀ c, Checks (P c) (T c)) : Checks (combine P) (totals T) :=
  ⟨fun i w => sumFourOK (fun c => (checks c).left i w),
   fun i k r => sumFourOK (fun c => (checks c).right i k r)⟩

/-- An absent pooled entry uses the full sheet at the same count. -/
def pooled (T : Fin 4 → Sheet) (P : PartialPage) (i : Bool) (k r : ℕ) :=
  match P.other i k r with
  | some v => v
  | none => (totals T).other i k r

def fineBill (n : ℕ) (T : Fin 4 → Sheet) (P : PartialPage)
    (i : Bool) (age : ℕ) (w : Window) :=
  match (if age = 3 then P.kept i w else none) with
  | some v => v
  | none =>
    let r := w.x+w.y+w.z
    pooled T P i w.k (ceilRow P i w.k r (n-w.k-r))

def invoice (n : ℕ) (T : ℕ → Fin 4 → Sheet) (P : ℕ → PartialPage) (b : ℕ) : Page :=
  if 8 ≤ b then
    ⟨fineBill n (T b) (P b),fun i k => pooled (T b) (P b) i k (n-k)⟩
  else zero

theorem pooledOK {T : Fin 4 → Sheet} {P : PartialPage} (h : Checks P (totals T))
    (i : Bool) (k r : ℕ) : pooled T P i k r = ∑ c, (T c).other i k r := by
  unfold pooled
  split
  · rename_i v eq
    exact (h.right i k r v eq).symm
  rfl

theorem invoiceOK (n : ℕ) (S T : ℕ → Fin 4 → Sheet) (P : ℕ → PartialPage)
    (checks : ∀ b, 8 ≤ b → b ≤ 10 → Checks (P b) (totals (T b)))
    (fine : ∀ b, 8 ≤ b → b ≤ 10 → ∀ c i w, (S b c).kept i w ≤ (T b c).kept i w)
    (pool : ∀ b, 8 ≤ b → b ≤ 10 → ∀ c i k r, (S b c).other i k r ≤ (T b c).other i k r) :
    Invoices n S (invoice n T P) := by
  intro b hb hi
  have h := checks b hb hi
  simp only [invoice,hb,if_true]
  constructor
  · intro i age w _ _ hw
    unfold fineBill
    split
    · rename_i v eq
      split at eq
      · rename_i ha
        left
        exact ⟨ha,(sum_le_sum fun c _ => fine b hb hi c i w).trans_eq (h.left i w v eq)⟩
      contradiction
    right
    have bounds := ceilBounds (P b) i w.k (w.x+w.y+w.z) (n-w.k-(w.x+w.y+w.z))
    refine ⟨_,bounds.1,by omega,?_⟩
    rw [pooledOK h]
    exact sum_le_sum fun c _ => pool b hb hi c i w.k _
  intro i k _
  rw [pooledOK h]
  exact sum_le_sum fun c _ => pool b hb hi c i k _

#print axioms invoiceOK
end Billing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
