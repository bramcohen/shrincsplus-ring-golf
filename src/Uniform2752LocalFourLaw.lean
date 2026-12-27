import Uniform2754ChainRimWarmCore
import Uniform2754OrdinaryHistoryProbeSeamBasic
/-!
Statement and proofs; built by the lead before landing.

LocalFour section 2: the law of the warm weight at a pending history, over `WarmCore` and
`SeamBasic` only. `basicLaw`: for a paired history `Paired.History p key w U 9 M v` with `v.live = false`,
`Seam.Law p w U (Warm.basicWeight v M)` holds. Supporting lemmas: `narrow` (a release at
`s <= 36` with `r <= 2` satisfies `s + 9 <= 36 + n` on a frontier site) and `freshAge`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm.LocalFour
open Finset Contacts Cover Batch Paths PhysicalRanks Paired Partial.Flex
open Ordinary2754.Triple.Seam (frontier)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem narrow {a w : Path} {s r n : ℕ} (hs : s≤36) (rel : Released a w s r)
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

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {M : ℚ}
  {v : Status} {u : ℕ} {key : X → Fin u} {n : ℕ} {a : X}

theorem freshAge (old : Paired.History p key w U 9 M v) (nv : v.live=false) (ha : a ∈ U)
    (f : n=8 ∨ frontier w n ((p a).site (36+n))) : age (36+n) v := by
  refine ⟨Ordinary2754.Triple.Seam.freshAge old nv ha f,?_⟩
  rintro b i r m rfl hb hr
  obtain ⟨_,_,hi,_,h,_⟩ := old.2
  rcases f with f|f
  · omega
  exact narrow (by omega) (h _ ha) hr f

theorem basicLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w U 9 M v) (nv : v.live=false) :
    Ordinary2754.Triple.Seam.Law p w U (Reentry.Partial.Warm.basicWeight v M) := by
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
  simp only [Reentry.Partial.Warm.basicWeight,if_true,Reentry.Partial.Warm.assigned,nv,Bool.false_eq_true,if_false]
  exact mul_le_mul_of_nonneg_left (Reentry.Partial.Warm.pinCap hu old lo sm f) ((Nat.cast_nonneg _).trans tot)

#print axioms basicLaw
