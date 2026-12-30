import R2Indicators2752
import SignLogCapSlotCouple2752

/-! See R2Indicators2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CapRowBounds (rowMod rowChildCap label120 deltaCap deltaFormula)
open Uniform2752.GiveUp.LogRows.Orders (Causal FreshAt coupleEquiv coupleEquiv_fresh)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open Uniform2752.CarryPath (Table)
variable {l n : ℕ} {J : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J}
  {ask : Fin n → Tape n → Option sp.N}

def exchange {X Y Z : Type} (e : Equiv.Perm (X × Z)) :
    (X × Y) × Z ≃ Z × (X × Y) where
  toFun w := ((e (w.1.1,w.2)).2, (e (w.1.1,w.2)).1, w.1.2)
  invFun w := (((e.symm (w.2.1,w.1)).1,w.2.2), (e.symm (w.2.1,w.1)).2)
  left_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    exact congrArg (fun u : X × Z => ((u.1,y),u.2)) (e.symm_apply_apply (x,z))
  right_inv := by
    rintro ⟨z,x,y⟩
    exact congrArg (fun u : X × Z => (u.2,u.1,y)) (e.apply_symm_apply (x,z))

def readerPerm (sp : DrawSplit J) {ask : Fin n → Tape n → Option sp.N} (hc : Causal ask) :
    (J → Ans) × Tape n ≃ Tape n × ((sp.N → Ans) × Table (2^256)) :=
  (Equiv.prodCongr sp.equiv (Equiv.refl _)).trans (exchange (coupleEquiv hc))

theorem readerPerm_fresh (hc : Causal ask) (v : J → Ans) (pad : Tape n) :
    ∀ t q, FreshAt ask t (readerPerm sp hc (v,pad)).1 q →
      (readerPerm sp hc (v,pad)).1 t = (sp.equiv v).1 q :=
  coupleEquiv_fresh hc (sp.equiv v).1 pad

def couplingOfCausal (out : Nondraw l sp.N) (hc : Causal ask) (event : Tape n → Prop)
    (transfer : ∀ (z : sp.N → Ans) (w : Tape n), (∀ t q, FreshAt ask t w q → w t = z q) → out.short z → event w) :
    Coupling (J → Ans) (Tape n) (failsOn sp out) event where
  Pad := Tape n
  Rest := (sp.N → Ans) × Table (2^256)
  perm := readerPerm sp hc
  covers w bad := transfer _ _ (readerPerm_fresh (sp := sp) hc w.1 w.2) bad

def upperOfCausal {i : Fin 3} (out : Nondraw (i.val+1) sp.N) (hc : Causal ask)
    (slot : Fin 2 → (Fin (oldChild (i.val+1)) ↪ Fin n)) (e : UpperEvents i (Tape n))
    (transfer : ∀ (z : sp.N → Ans) (w : Tape n), (∀ t q, FreshAt ask t w q → w t = z q) → out.short z →
      e.event (oldOverflow (l := i.val+1) slot) w) : UpperInput i sp :=
  ⟨out,n,oldBucket (by omega) slot,e,couplingOfCausal (sp := sp) out hc _ transfer⟩

def ownerOfCausal (out : Nondraw 0 sp.N) (hc : Causal ask)
    (slot : Fin 2 → (Fin (oldChild 0) ↪ Fin n)) (e : OwnerEvents (Tape n))
    (transfer : ∀ (z : sp.N → Ans) (w : Tape n), (∀ t q, FreshAt ask t w q → w t = z q) → out.short z →
      e.event (oldOverflow (l := 0) slot) w) : OwnerInput sp :=
  ⟨out,n,oldBucket (by decide) slot,e,couplingOfCausal (sp := sp) out hc _ transfer⟩

#print axioms readerPerm_fresh
#print axioms exchange
#print axioms readerPerm
#print axioms couplingOfCausal
#print axioms upperOfCausal
#print axioms ownerOfCausal
end Uniform2752.Reuse.Mask.LogRows
end
