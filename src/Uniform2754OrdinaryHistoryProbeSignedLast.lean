import Uniform2754ChainRimWarm
import Uniform2754OrdinaryHistoryProbeSignedInvoice
import Uniform2754OrdinaryHistoryDrawPrecise
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

open Reentry.Partial.Flex.Wide.History2754

def Qualified {X : Type} (p : X → Path) (w : Path) (U : Finset X)
    (s : Status) (A : Bool → ℚ) : Prop :=
  if s.live then (∀ x ∈ U,(p x).site 36=w.site 36) ∧ Reentry.Sparse p blank U 36 (A false)
  else Law p w U A

theorem qualified {X : Type} {p : X → Path} {w : Path} {U : Finset X}
    {u : ℕ} {key : X → Fin u} {v : Status} {M : ℚ}
    (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v) :
    Qualified p w U (Reentry.Partial.Flex.normalize v) (Warm.basicWeight v M) := by
  rw [Qualified,normalLive]
  cases v with
  | pending => exact Warm.basicLaw hu hw old rfl
  | released => exact Warm.basicLaw hu hw old rfl
  | centered => exact ⟨fun x hx => (old.1 x hx).mpr rfl,old.2⟩

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


section
variable {D R K : Finset X} {v : Status} {a z₈ : ℚ} {l : Run}
omit [DecidableEq X] in
theorem lastLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w D 8 a v) (s : R ⊆ D) (ne : R.Nonempty) (sub : K ⊆ R)
    (model : ∀ x ∈ R,Models (p x) w 32 l)
    (next : Paired.History p key w R 9 z₈ (v.after 8 (.plain l) true))
    (o : Option Wide.Ticket) (dark : ∀ t,o=some t → l=.dark)
    (hit : ∀ t,o=some t → ∀ x ∈ K,t.keeps 32 (p x) w) :
    Qualified p w K (Wide.pairStatus (v.after 8 (.plain l) true) none o)
      (fun e => z₈ * pairRate (v.after 8 (.plain l) true) u none o e) := by
  cases o with
  | none =>
    simp only [pairRate,Wide.pairStatus,Wide.nameAfter,←Warm.normalScale]
    exact qualified hu hw (Wide.smaller next sub)
  | some t =>
    obtain rfl := dark t rfl
    change Paired.History p key w R 9 z₈ v at next
    have before := darkOld old s ne model next
    have n := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw before)
    have h := t.load hw before (by decide) le_rfl n sub (hit t rfl)
    change Law p w K (fun y =>
      z₈ * Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.fee (32+t.d.val) t.j (options 8 t.j t.n) (t.rate u 8 v) y)
    simp only [←scaleFee]
    exact feeLaw (fromClub h) (by omega) (Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.reaches (hit t rfl))
end


#print axioms lastLaw
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
