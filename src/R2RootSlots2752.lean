import R2Coupling2752
import SignLogCapNondraw2752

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

open Uniform2752.GiveUp.LogRows.Orders (RootModel Label oldWidth)
open ShrincsGolfCandidate.Match (pr)

variable {Q V : Type} {i : Fin 4} (M : RootModel Q V i)

theorem old_width_eq (i : Fin 4) : oldChild i.val = oldWidth i.val := by
  fin_cases i <;> rfl

def oldSlots (side : Fin 2) : Fin (oldChild i.val) ↪ Fin M.T :=
  (Fin.castLEEmb (old_width_eq i).le).trans
    (if side = 0 then M.oldLeftSlots else M.oldRightSlots)

def prefixOverflow (z : Q → Ans) : Prop :=
  ∃ x y, M.rawPhys z = some (x,y) ∧
    ∃ (side : Fin 2) (b : Fin (rowMod i.val)) (seen : Finset (Fin (oldChild i.val))),
      257 ≤ seen.card ∧ ∀ k ∈ seen, ∃ a : Label,
        (if side = 0 then x else y)[k.val]? = some a ∧
        a.val % 2^120 % rowMod i.val = b.val

theorem slot_label {w : Tape M.T} {x y : List Label} (raw : M.rawSlot w = some (x,y))
    {side : Fin 2} {k : Fin (oldChild i.val)} {a : Label}
    (look : (if side = 0 then x else y)[k.val]? = some a) :
    label120 (rowMod i.val) (w (oldSlots M side k)) = a.val % 2^120 % rowMod i.val := by
  cases l : M.left.evalSlot (w ∘ M.eL) with
  | none => rw [M.rawSlot_none_left w l] at raw; contradiction
  | some xs =>
    cases r : M.right.evalSlot (w ∘ M.eR) with
    | none => rw [M.rawSlot_none_right w xs l r] at raw; contradiction
    | some ys =>
      rw [M.rawSlot_some w xs ys l r] at raw
      cases raw
      unfold oldSlots
      by_cases h : side = 0
      · rw [if_pos h] at look ⊢
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp look
        rw [List.getElem_map] at eq
        rw [← eq,M.left.slot_entry (w ∘ M.eL) xs k.val (by simpa using lt) l,M.label_mod_left] <;> rfl
      · rw [if_neg h] at look ⊢
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp look
        rw [List.getElem_map] at eq
        rw [← eq,M.right.slot_entry (w ∘ M.eR) ys k.val (by simpa using lt) r,M.label_mod_right] <;> rfl

theorem prefix_transfer (z : Q → Ans) (w : Tape M.T)
    (fresh : ∀ t q, FreshAt M.ask t w q → w t = z q)
    (bad : prefixOverflow M z) : oldOverflow (l := i.val) (oldSlots M) w := by
  obtain ⟨x,y,raw,side,b,seen,many,hit⟩ := bad
  rw [M.raw_coupled_eq z w fresh] at raw
  apply stopped_hits side b seen many
  intro k hk
  obtain ⟨a,look,eq⟩ := hit k hk
  exact (slot_label M (side := side) (k := k) raw look).trans eq

variable {J : Type} [Fintype J] [DecidableEq J] (sp : DrawSplit J)

def rootCoupling (R : RootModel sp.N V i) :
    Coupling (J → Ans) (Tape R.T)
      (fun v => prefixOverflow R (sp.equiv v).1) (oldOverflow (l := i.val) (oldSlots R)) where
  Pad := Tape R.T
  Rest := (sp.N → Ans) × CarryPath.Table (2^256)
  perm := readerPerm sp R.causal
  covers w bad :=
    prefix_transfer R _ _ (readerPerm_fresh (sp := sp) R.causal w.1 w.2) bad

theorem prefix_overflow_le (R : RootModel sp.N V i) :
    pr (fun v => prefixOverflow R (sp.equiv v).1) ≤ (deltaCap i.val : ℝ) :=
  (rootCoupling sp R).bound.trans (old_overflow_le i.isLt (oldSlots R))

#print axioms old_width_eq
#print axioms slot_label
#print axioms prefix_transfer
#print axioms prefix_overflow_le
#print axioms rootCoupling
end Uniform2752.Reuse.Mask.LogRows
end
