import Uniform2752InteriorFoldCover
import Alias29ContactsFrontier
import Alias29WaveVacancies

/-!
# Depth-eight coverage of the live outer child (C4)

InteriorFold plan §3, *Coverage*, and Sites §2 *Depth-eight coverage*
(`docs/reduction/Uniform2754WorkerThreeEarlySites.md`).  At a valid unresolved slot `t ≤ 36`
with `D_t` and `O_{t+1}` empty, the outer child is joined and unvisited at `T = t+2` (`claim1`).
In any frame at that child, every depth-eight index in `[0, 256)` is blocked by a marker or has an
open site (`FrameOf.frontier`), and distinct open indices have distinct known sites
(`Wave.vacancies`).  So with a valid wave word `z` at load `q ≥ |H|`, at most
`window q z (36-t) 256` indices are unblocked (`open_count`), and at least
`256 - window q z (36-t) 256` are covered (`coverage`).  This is the coverage `c_t`, with the
wave window in place of the cap sequence `K` (Sites §2: the window is `W` with `G_s = reach(z,s)`).
The positive cover `F_t` built on it is left to the route.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H : Type} [Fintype H] (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)

/-- The unblocked depth-eight indices of a frame at date `T`. -/
def unblocked (f : FrameOf) (T : ℕ) : Finset ℤ :=
  (Ico (0 : ℤ) 256).filter fun x => ¬ f.blocked p T 8 x

/-- At most `window q z (36-t) 256` depth-eight indices of the outer child are unblocked. -/
theorem open_count (t : ℕ) (ht : t ≤ 36) (ok : Valid p w u v t) (un : Unres p w u v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) {q z : ℕ} (hq : Fintype.card H ≤ q)
    (vz : Wave.valid q z) :
    (unblocked p f (t+2)).card ≤ Wave.window q z (36 - t) 256 := by
  obtain ⟨J, nV⟩ := claim1 p w u v t (by omega) ok un nD nO
  rw [← hf] at J nV
  have e : 36 - t = 46 - (t + 2 + 8) := by omega
  rw [e]
  refine Wave.vacancies (p := p) (f := f) (h := 8) hq vz (by omega) (by omega) (by norm_num) _
    (filter_subset _ _) ?_
  intro x hx
  obtain ⟨hx1, hb⟩ := mem_filter.mp hx
  obtain ⟨lo, hi⟩ := mem_Ico.mp hx1
  have s : (8 : ℕ) ≤ 44 - t := by omega
  have fr := FrameOf.frontier f p (t+2) J nV 8 s x lo (by simpa [Geometry.size] using hi)
  rw [show 46 - (t+2) = 44 - t by omega]
  exact fr.resolve_left hb

/-- Coverage `c_t`: at least `256 - window q z (36-t) 256` depth-eight indices of the outer child
are covered by markers. -/
theorem coverage (t : ℕ) (ht : t ≤ 36) (ok : Valid p w u v t) (un : Unres p w u v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) {q z : ℕ} (hq : Fintype.card H ≤ q)
    (vz : Wave.valid q z) :
    256 ≤ ((Ico (0 : ℤ) 256).filter fun x => f.blocked p (t+2) 8 x).card +
      Wave.window q z (36 - t) 256 := by
  have c := open_count p w u v t ht ok un nD nO f hf hq vz
  have s := card_filter_add_card_filter_not (s := Ico (0 : ℤ) 256)
    (fun x => f.blocked p (t+2) 8 x)
  rw [Int.card_Ico] at s
  unfold unblocked at c
  omega

#print axioms open_count
#print axioms coverage

end
end Short2755.Primary.RootGame.Alias29.Contacts.Cover
