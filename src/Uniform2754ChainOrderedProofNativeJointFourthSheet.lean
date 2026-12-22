import Uniform2754ChainOrderedProofNativeJointFourthCap
import Uniform2754ChainOrderedProofNativeJointFourthLift
import Uniform2754ChainOrderedProofNativeFrame
import Uniform2754ChainPrefixProofSparseLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Joint
open Contacts Paths Finset Batch Ending Gather.Fourth
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Census
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option Elab.async false

def target (F : Gather.Fourth.Rates) (t n : ℕ) (p : Fin 44) (u : ℕ) : Sheet :=
  let S := selectedSheet t p (blockAt p) (p.val%4) u n
  if p.val%4=3 then
    { S with
      kept := fun i w => charge F (sliced 3) t 16 (blockAt p).val n w.k i
                         (Packed.detail 16 (blockAt p).val n w) (Census.selected t n p w) }
  else S

theorem earlier (F : Gather.Fourth.Rates) (t n : ℕ) (p : Fin 44) (u : ℕ) (h : p.val%4≠3) :
    target F t n p u=selectedSheet t p (blockAt p) (p.val%4) u n := by
  simp [target,h]

theorem pooled (F : Gather.Fourth.Rates) (t n : ℕ) (p : Fin 44) (u : ℕ) :
    (target F t n p u).other=(selectedSheet t p (blockAt p) (p.val%4) u n).other := by
  simp only [target]
  split <;> rfl

theorem upper {A : Deck} {F : Gather.Fourth.Rates} (ok : Gather.Fourth.Direct A 28 F)
    (fit : Matches A 28 (cells (sliced 3))) (t n : ℕ) (p : Fin 44) (u : ℕ)
    (hp : 32≤p.val) (i : Bool) (w : Window) :
    (selectedSheet t p (blockAt p) (p.val%4) u n).kept i w ≤ (target F t n p u).kept i w := by
  by_cases h : p.val%4=3
  · simp only [target,h,if_true]
    rw [Contract.width t p (blockAt p) 3 u 16 n (by simp only [blockAt];omega),←Contract.plainEq]
    have same (o : Bool) (a : ℕ) (ha : t≤a) : Census.selected t n p w o a=Census.selected t n p w false a := by
      funext s
      simp [Census.selected,Census.blend,not_lt.mpr ha,Invoice.readyPool]
    have z := charge_le ok fit t 16 (blockAt p).val n w.k i
      (Packed.detail 16 (blockAt p).val n w) (Census.selected t n p w) same
    rw [Contract.costEq,Brief.chargeEq _ _ _ 3 _ _ _ _ (by decide)] at z
    exact z
  rw [earlier _ _ _ _ _ h]

variable {n : ℕ} {p : Fin 44} {H : Contract.Caps n p}
def priced (F : Gather.Fourth.Rates) (X : Library 28) (P : Contract.Pool H) (t : ℕ) (b : Fin 11) : Sheet :=
  ⟨fun i w => charge F X t 16 b.val n w.k i (Packed.detail 16 b.val n w)
    (Contract.pricing P t w),fun _ _ _ => 0⟩

theorem frames {X : Library 28} {F : Gather.Fourth.Rates} {t : ℕ} {b : Fin 11}
    (P : Contract.Pool H) (u : ℕ) (ok : X=sliced 3) (hb : blockAt p=b) (hc : p.val%4=3)
    (L : List (Frame (fineCheck (priced F X P t b)))) {B : Sheet}
    (M : List (Frame (poolCheck B)))
    (pool : ∀ x ∈ concat M, (selectedSheet t p b 3 u n).other x.1 x.2.1 x.2.2.1=x.2.2.2) :
    Sparse.Checks (Sparse.fromRows (concat L) (concat M)) (target F t n p u) := by
  apply Sparse.fromRowsOK
  · intro x hx
    have eq := concatOK L x hx
    simp only [fineCheck,priced,ok,Contract.pricingEq] at eq
    simpa only [target,hc,if_true,hb] using eq
  · rw [pooled,hb,hc]
    exact pool
#print axioms upper
#print axioms frames
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Joint
