import R3uCalls2752
import R3uPhysical2752

noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
attribute [local irreducible] layoutDeep

theorem _root_.Ready2752.ZeroFilter.checked
  {J : Type} {l : ℕ} (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop) :
    (a.recorded run).zero = run ↔ ∀ t c v, run t c v → a.zero t c v := by
  constructor
  · intro eq t c v hr
    have h : (a.recorded run).zero t c v := by rw [eq]; exact hr
    exact h.1
  · intro h
    funext t c v
    exact propext ⟨And.right, fun hr => ⟨h t c v hr, hr⟩⟩

#print axioms _root_.Ready2752.ZeroFilter.checked
end Uniform2752.Reuse.Mask.LogRows
end
