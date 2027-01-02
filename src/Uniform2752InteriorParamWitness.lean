import Uniform2752InteriorParamSource

/-! Five markers at slot 41 and the finite per-term repair. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.Cover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def five : EndTree.Term := {(2,0),(2,1),(2,2),(2,3),(2,4)}

theorem lateFive (b : ℕ) : five ∈ EndTree.forest 3 b := by
  rw [EndTree.forest,if_neg (by decide : (3:ℕ) ≠ 1)]
  decide +kernel

theorem tooMany (f : ↥five → Fin 4) : ¬ Function.Injective f := by
  intro inj
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fin] at h
  exact absurd h (by decide +kernel)

variable {q : ℕ}

def leastLabel (P : Fin q → Prop) : Option (Fin q) :=
  let S := univ.filter P
  if h : S.Nonempty then some (S.min' h) else none

theorem labelSpec {P : Fin q → Prop} (h : ∃ i, P i) :
    ∃ i, leastLabel P = some i ∧ P i ∧ ∀ j, P j → i ≤ j := by
  let S := univ.filter P
  obtain ⟨j,hj⟩ := h
  have ne : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine ⟨S.min' ne,?_,(mem_filter.mp (S.min'_mem ne)).2,?_⟩
  · exact dif_pos ne
  · exact fun l hl => S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hl⟩)

theorem splitRecord {Y : Type} [Fintype Y] (v : Y) (mass : ℚ) :
    (∑ y : Y, if v = y then mass else 0) = mass := by simp

def Needs : OrdTerm → Type
  | .unit => Empty
  | .direct | .outer => Unit
  | .earlyPoly m => ↥m.val
  | .lateTree m => ↥m.val

instance (o : OrdTerm) : Fintype (Needs o) := by
  cases o <;> unfold Needs <;> infer_instance

def request (p : Tapes (Fin q)) (w : Path) (S : SlotData) (t : ℕ) :
    (o : OrdTerm) → Needs o → Fin q → Prop
  | .unit, i => nomatch i
  | .direct, _ => fun l => p.pos l t = siteD w t
  | .outer, _ => fun l => p.pos l (t+1) = siteO w t
  | .earlyPoly _, i => S.frame.marker p (t+2) i.val.1.val i.val.2.val
  | .lateTree _, i => S.frame.marker p (t+2) i.val.1 i.val.2

theorem requested {p : Tapes (Fin q)} {w : Path} {u : Fin q → ℕ → ℕ} {v : ℕ → ℕ}
    {S : SlotData} {t : ℕ} {o : OrdTerm} (nz : slotMass p w u v S t o ≠ 0)
    (i : Needs o) : ∃ l, request p w S t o i l := by
  cases o with
  | unit => exact Empty.elim i
  | direct | outer =>
    unfold slotMass at nz
    split at nz
    · rename_i h
      exact h.2
    · exact (nz rfl).elim
  | earlyPoly m =>
    unfold slotMass at nz
    split at nz
    · rename_i h
      have mem := h.2.2.2.2.2 i.property
      exact (mem_filter.mp mem).2.1.2
    · exact (nz rfl).elim
  | lateTree m =>
    unfold slotMass at nz
    split at nz
    · rename_i h
      exact h.2.2.2.2.2.2 _ i.property
    · exact (nz rfl).elim

#print axioms lateFive
#print axioms tooMany
#print axioms labelSpec
#print axioms splitRecord
#print axioms requested
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
