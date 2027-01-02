import Uniform2754OrdinaryHistoryProbeSeamScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

theorem freshDelay {a w : Path} {s r n : ℕ} (hs : s≤36) (rel : Released a w s r)
    (hr : r ≤ 4) (f : frontier w n (a.site (36+n))) : s+8 ≤ 36+n := by
  by_contra! v
  obtain ⟨d,k,_,lo,hi⟩ := rel
  have g := physicalGap (unitTape a) w s (36+n-s) () k
  rw [Nat.add_sub_of_le (by omega : s≤36+n)] at g
  obtain ⟨z,h,l,u,_⟩ := gapBound (m:=4) g (by omega) (by omega)
  have b := size_mono (by omega : 36+n-s ≤ 7)
  change _ ≤ 128 at b
  have c := size_mono (by omega : n ≤ 7)
  change _ ≤ 128 at c
  obtain ⟨y,⟨i,li,ui,ei⟩,hy⟩ := f
  obtain ⟨j,lj,uj,ej⟩ := tapeReach w.site w.dir w.follows 36 n
  change Geometry.same z ((a.site (36+n)).val-(w.site (36+n)).val : ℤ) at h
  apply aliasSeparated hy (z:=z+j-i) _ (by omega) (by omega)
  unfold Geometry.same at *
  omega

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {M : ℚ}
  {v : Status} {u : ℕ} {key : X → Fin u} {n : ℕ} {a : X}

theorem freshAge (old : Paired.History p key w U 9 M v) (nv : v.live=false) (ha : a ∈ U)
    (f : n=8 ∨ frontier w n ((p a).site (36+n))) : oldEnough (36+n) v := by
  cases v with
  | pending => trivial
  | centered => contradiction
  | released b i r m =>
    obtain ⟨_,hb,hi,ok,h,_⟩ := old.2
    change 4*b+i+1+8 ≤ 36+n
    rcases f with f|f
    · omega
    have := ok.1
    exact freshDelay (by omega) (h _ ha) (by omega) f

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {M : ℚ}
  {v : Status} {u : ℕ} {key : X → Fin u} {n : ℕ} {a : X}

theorem basicLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w U 9 M v) (nv : v.live=false) :
    Law p w U (basicWeight v M) := by
  have b := basic hu hw old
  simp only [Reentry.Partial.Flex.normalize,nv,Bool.false_eq_true,if_false] at b
  have tot := Paired.totalHistory hu hw old
  refine ⟨b,tot,?_⟩
  rintro n hn y hy T sub ⟨a,ha⟩ pin
  have e : n=8 ∨ frontier w n ((p a).site (36+n)) := by rw [pin a ha];exact hy
  have f := freshAge old nv (sub ha) e
  have sm : 36+n ≤ 44 := by omega
  have lo : 36 ≤ 36+n := by omega
  have s := initialPin hw old sub (readyLate old lo) sm pin
  apply sparseMono p s (Subset.refl _)
  simp only [basicWeight,if_true,Reentry.Partial.Flex.assigned,nv,Bool.false_eq_true,if_false]
  exact mul_le_mul_of_nonneg_left (pinCap hu old lo sm f) ((Nat.cast_nonneg _).trans tot)

theorem centerLaw
    (old : Paired.History p key w U 9 M .centered) :
    Reentry.Sparse p blank U 36 M := by
  exact old.2

end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
