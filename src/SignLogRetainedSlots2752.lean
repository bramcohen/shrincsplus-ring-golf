import SignLogRetainedDraw2752

/-! See SignLogRetainedSlots2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (width start repeats handoff)
open PathWire (slot topCount ownerStart owner ownerNode lowerNode topNode)
variable {j : Fin 36} {m : ℕ}

def readSibling (s : MachineState) (p : Word) := HT3.value (s.getMem p) (s.getMem (p+8))

def Retained.lowerValue (r : Retained x d w z s i) (l : Lower.Layer) (m : ℕ) :=
  readSibling (r.pr.first l) (Lower.sibling l (PathWire.row x.p l) (m+1) (r.pr.pairs l))

def Retained.physical (r : Retained x d w z s i) (g : Fin 5) (m : ℕ) : ℕ :=
  match g.val with
  | 0 => readSibling s (OwnerPath.sibling x.rowIndex m (observed (profile x.p) x.rowIndex s))
  | 1 => r.lowerValue .ht0 m
  | 2 => r.lowerValue .ht1 m
  | 3 => r.lowerValue .ht2 m
  | _ => readSibling d (HT3.ptr (HT3.sibling x.p.2.2.2.val (m+1)))

def lowerGroup (l : Lower.Layer) : Fin 5 := Lower.byLayer l 3 2 1

theorem lowerLayout (l : Lower.Layer) : ∀ k : Fin 4,
    width k (lowerGroup l) = PathWire.count k l ∧
    (Verifier.PathBudget.start k (lowerGroup l)).val + PathWire.start k l + PathWire.count k l = 36 := by
  cases l <;> decide +kernel

theorem topLayout : ∀ k : Fin 4, width k 4 = topCount k ∧
    (Verifier.PathBudget.start k 4).val + topCount k = 36 := by decide +kernel

theorem ownerLayout : ∀ k : Fin 4, width k 0 = OwnerPath.top (PathWire.owner k) + 1 ∧
    (Verifier.PathBudget.start k 0).val + PathWire.ownerStart k + OwnerPath.top (PathWire.owner k) = 35 := by decide +kernel

theorem Retained.lowerSource (r : Retained x d w z s i) (l : Lower.Layer)
    (hm : m < width (profile x.p) (lowerGroup l))
    (hj : j.val = (Verifier.PathBudget.start (profile x.p) (lowerGroup l)).val + m) :
    r.o.val j = r.lowerValue l m := by
  let k := profile x.p
  let q := PathWire.count k l - (m+1)
  obtain ⟨size,room⟩ := lowerLayout l k
  change m < width k (lowerGroup l) at hm
  change j.val = (Verifier.PathBudget.start k (lowerGroup l)).val + m at hj
  have hq : q < PathWire.count k l := by unfold q; omega
  have pos : slot (PathWire.start k l + q) = j := by
    apply Fin.ext
    change 35 - (PathWire.start k l + q) = j.val
    unfold q
    omega
  have e := r.source j (lowerNode x.p l (r.pr.pairs l) (r.pr.first l) q)
    (.inr (.inl ⟨l,q,hq,pos,rfl⟩))
  unfold lowerNode at e
  rw [show PathWire.count (profile x.p) l - (q+1) + 1 = m+1 by
    change PathWire.count k l - (q+1) + 1 = m+1
    unfold q
    omega] at e
  exact e

theorem Retained.topSource (r : Retained x d w z s i)
    (hm : m < width (profile x.p) 4) (hj : j.val = (Verifier.PathBudget.start (profile x.p) 4).val + m) :
    r.o.val j = r.physical 4 m := by
  obtain ⟨size,room⟩ := topLayout (profile x.p)
  let q := topCount (profile x.p) - (m+1)
  have hq : q < topCount (profile x.p) := by unfold q; omega
  have pos : slot q = j := by
    apply Fin.ext
    change 35-q = j.val
    unfold q
    omega
  have e := r.source j (topNode x.p d q) (.inl ⟨q,hq,pos,rfl⟩)
  unfold topNode at e
  rw [show topCount (profile x.p) - (q+1) + 1 = m+1 by unfold q; omega] at e
  exact e

theorem Retained.ownerSource (r : Retained x d w z s i)
    (hm : m < width (profile x.p) 0) (hj : j.val = (Verifier.PathBudget.start (profile x.p) 0).val + m) :
    r.o.val j = r.physical 0 m := by
  let k := profile x.p
  change m < width k 0 at hm
  change j.val = (Verifier.PathBudget.start k 0).val + m at hj
  obtain ⟨size,room⟩ := ownerLayout k
  let q := OwnerPath.top (PathWire.owner k) - m
  have hq : q ≤ OwnerPath.top (PathWire.owner k) := Nat.sub_le _ _
  have pos : slot (PathWire.ownerStart k + q) = j := by
    apply Fin.ext
    change 35-(PathWire.ownerStart k + q) = j.val
    unfold q
    omega
  have g := r.offer
  rw [r.idx] at g
  obtain ⟨hit,good⟩ := g.done.selected_iff.mp g.hit
  have back := OwnerFinish.returned g.done hit good (g.saved.route g.header g.pair g.links)
  have e := r.source j (ownerNode k x.rowIndex (observed k x.rowIndex s) i q)
    (.inr (.inr ⟨q,hq,pos,rfl⟩))
  rw [PathWire.ownerNode_callback g.done back.trail (g.links.separated g.pair) q] at e
  unfold ownerNode at e
  rw [show OwnerPath.top (PathWire.owner k) - q = m by unfold q; omega] at e
  exact e

theorem Retained.slotValue (r : Retained x d w z s i) (g : Fin 5)
    (hm : m < width (profileIndex r.a) g) (hj : j.val = (Verifier.PathBudget.start (profileIndex r.a) g).val + m) :
    r.o.val j = r.physical g m := by
  rw [r.idx] at hm hj
  have five : ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
  rcases five g with rfl|rfl|rfl|rfl|rfl
  · exact r.ownerSource hm hj
  · exact r.lowerSource .ht0 hm hj
  · exact r.lowerSource .ht1 hm hj
  · exact r.lowerSource .ht2 hm hj
  · exact r.topSource hm hj

#print axioms readSibling
#print axioms Retained.lowerValue
#print axioms Retained.physical
#print axioms lowerGroup

#print axioms lowerLayout
#print axioms topLayout
#print axioms ownerLayout
#print axioms Retained.lowerSource
#print axioms Retained.topSource
#print axioms Retained.ownerSource
#print axioms Retained.slotValue
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
