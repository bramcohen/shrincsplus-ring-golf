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

private theorem narrowDelay {a w : Path} {s r n : ℕ} (hs : s≤36) (rel : Released a w s r)
    (hr : r ≤ 2) (f : frontier w n (a.site (36+n))) : s+9 ≤ 36+n := by
  by_contra! v
  obtain ⟨d,k,_,lo,hi⟩ := rel
  have g := physicalGap (unitTape a) w s (36+n-s) () k
  rw [Nat.add_sub_of_le (by omega : s≤36+n)] at g
  obtain ⟨z,h,l,u,_⟩ := gapBound (m:=2) g (by omega) (by omega)
  have b := size_mono (by omega : 36+n-s ≤ 8)
  change _ ≤ 256 at b
  have c := size_mono (by omega : n ≤ 8)
  change _ ≤ 256 at c
  obtain ⟨y,⟨i,li,ui,ei⟩,hy⟩ := f
  obtain ⟨j,lj,uj,ej⟩ := tapeReach w.site w.dir w.follows 36 n
  change Geometry.same z ((a.site (36+n)).val-(w.site (36+n)).val : ℤ) at h
  apply aliasSeparated hy (z:=z+j-i) _ (by omega) (by omega)
  unfold Geometry.same at *
  omega


private theorem warmAge {X : Type} {p : X → Path} {w : Path} {U : Finset X}
    {u : ℕ} {key : X → Fin u} {v : Status} {M : ℚ} {a : X} {n : ℕ}
    (old : Paired.History p key w U 9 M v) (nv : v.live=false) (ha : a ∈ U)
    (f : n=8 ∨ frontier w n ((p a).site (36+n))) : Warm.age (36+n) v := by
  rcases f with rfl|f
  · exact Warm.full old nv
  refine ⟨freshAge old nv ha (.inr f),?_⟩
  rintro b i r m rfl hb hr
  obtain ⟨_,_,hi,_,rel,_⟩ := old.2
  exact narrowDelay (by omega) (rel _ ha) hr f

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {M : ℚ}
  {v : Status} {u : ℕ} {key : X → Fin u} {n : ℕ} {a : X}

private theorem warmLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w U 9 M v) (nv : v.live=false) :
    Law p w U (Warm.basicWeight v M) := by
  have b := Warm.basic hu hw old
  simp only [Reentry.Partial.Flex.normalize,nv,Bool.false_eq_true,if_false] at b
  have tot := Paired.totalHistory hu hw old
  refine ⟨b,tot,?_⟩
  rintro n hn y hy T sub ⟨a,ha⟩ pin
  have e : n=8 ∨ frontier w n ((p a).site (36+n)) := by rw [pin a ha];exact hy
  have f := warmAge old nv (sub ha) e
  have sm : 36+n ≤ 44 := by omega
  have lo : 36 ≤ 36+n := by omega
  have s := initialPin hw old sub (readyLate old lo) sm pin
  apply sparseMono p s (Subset.refl _)
  simp only [Warm.basicWeight,if_true,Warm.assigned,nv,Bool.false_eq_true,if_false]
  exact mul_le_mul_of_nonneg_left (Warm.pinCap hu old lo sm f) ((Nat.cast_nonneg _).trans tot)

theorem qualified {X : Type} {p : X → Path} {w : Path} {U : Finset X}
    {u : ℕ} {key : X → Fin u} {v : Status} {M : ℚ}
    (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v) :
    Qualified p w U (Reentry.Partial.Flex.normalize v) (Warm.basicWeight v M) := by
  rw [Qualified,normalLive]
  cases v with
  | pending => exact warmLaw hu hw old rfl
  | released => exact warmLaw hu hw old rfl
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
