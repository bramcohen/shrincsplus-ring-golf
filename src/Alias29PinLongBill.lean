import Alias29PinChain
import Alias29PinLongPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {r : Run} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
theorem readyLate (old : Paired.History p key w S 9 M g) {t : ℕ} (l : 36≤t) : ready 9 t g := by
  cases g with
  | centered => exact l
  | pending => trivial
  | released a i rad mark =>
    have x := old.2.2.1
    have y := old.2.2.2.1
    change 4*a+i+1 ≤ t
    omega
theorem longArrive (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) (sub : T ⊆ S)
    (h : r.valid8) (t : r.toll=1) (m : ∀ x ∈ T, Models8 (p x) w r) :
    (T.card:ℚ) ≤ M * startPin u 9 (36+r.first8) g / 2^(r.finalBit8-r.first8) := by
  have d : r ≠ .dark := by rintro rfl; contradiction
  obtain ⟨_,l,k⟩ := Run.span8 h d
  have z := initialPin hw old sub (readyLate old (t:=36+r.first8) (by omega))
    (by omega) (fun x hx => prescribedSite8 (m x hx) t)
  exact longPrice h d z (Subset.refl _) m
theorem longInitial {j : ℕ}
    (old : Paired.History p key w S 9 M .centered) (sub : T ⊆ S) (h : j ≤ 8)
    (m : ∀ x ∈ T, Models8 (p x) w (.initial j)) :
    (T.card:ℚ) ≤ M/2^(min (j+1) 8) :=
  longPrice (r:=.initial j) h (by simp) old.2 sub m
#print axioms longArrive
#print axioms longInitial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
