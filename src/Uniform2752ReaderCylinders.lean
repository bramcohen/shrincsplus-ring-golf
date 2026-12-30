import Uniform2752ReaderEndpoints
import SignLogImage2752

/-! ReaderRowsLog2752 §3. A completed successful call records only
examined queries and opposite tips. Physical extraction of these
records, failed calls and isolated exits is a separate obligation. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf ShrincsGolf.Riscv Alias29.Shortage Alias29.U2752
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
attribute [local irreducible] layoutDeep

structure Cylinders (J : Type) (l : ℕ) where
  success : (J → Option Ans) → Opp l → Prop
  common : ∀ r s o p, success r o → success s p →
    (∀ j x y, r j = some x → s j = some y → x = y) → r = s ∧ o = p

namespace Cylinders
variable {J : Type} {l : ℕ} (C : Cylinders J l)

def matchesBlock (r : J → Option Ans) (v : J → Ans) :=
  ∀ j x, r j = some x → v j = x

def select (v : J → Ans) : Option (Opp l) :=
  if h : ∃ o, ∃ r, C.success r o ∧ matchesBlock r v then some h.choose else none

theorem select_of_success {r : J → Option Ans} {o : Opp l} {v : J → Ans}
    (ok : C.success r o) (hv : matchesBlock r v) : C.select v = some o := by
  have h : ∃ p, ∃ s, C.success s p ∧ matchesBlock s v := ⟨o,r,ok,hv⟩
  rw [select, dif_pos h]
  obtain ⟨s,hs,hm⟩ := h.choose_spec
  exact congrArg some (C.common s r _ _ hs ok
    (fun j x y hx hy => (hm j x hx).symm.trans (hv j y hy))).2

end Cylinders

structure Paid (J : Type) (l : ℕ) where
  successes : Tri l → Fin (newCT (l+1)) → Cylinders J l
  zero : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop
  separate : ∀ t c v r o, (successes t c).success r o →
    Cylinders.matchesBlock r v → ¬ zero t c v

structure Projections (D : Finset Query) (im : Image) where
  ht3 : Tri 3 → Cylinders (J_HT3 D) 3
  ht2 : ∀ d, Paid ((layoutDeep D).top.J d) 2
  ht1 : ∀ s, Paid ((layoutDeep D).suffix.J s) 1
  ht0 : ∀ b, Paid ((layoutDeep D).branch.J b) 0
  ownerExitOne : ∀ p, Fin (newCT 0) → ((layoutDeep D).leaf.J p → Ans) → Prop

abbrev Calls (D : Finset Query) := Projections D (SignerLog.sub.image .sign)

end
end Uniform2752.Reuse.Mask.LogRows
