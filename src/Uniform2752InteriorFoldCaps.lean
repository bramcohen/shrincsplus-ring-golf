import Uniform2752InteriorFoldCoverage
import Uniform2752InteriorFoldLaw

/-!
# Coverage at supplied caps, and two draw projections

`Wave.window q z` reads the caps `bound z n` of one wave word. Here the window takes the caps as a
function `K` of the date `s`, with the single premise `(known p s).card ≤ K s` for `1 ≤ s ≤ 46`
(`Caps`). This is the window `W_K(s, w)` of `coverage` in `Uniform2754WorkerThreeEarlyWave.py`
(`K[46] = q`, `K[s] = min(reach(z,s), reach(u,s), reach(d,s+1))` from the three-word book),
indexed so that `windowK q K (46-s) w = W_K(s, w)`.

* `spanK`, `vacanciesK`: `Wave.span` and `Wave.vacancies` at caps `K`.
* `open_countK`, `coverageK`: the C4 coverage at caps `K`, at least `256 - windowK q K (36-t) 256`
  covered depth-eight indices of the outer child (`W_K(t+10, 256)`). The script also subtracts
  `2*[t=35]`, which only weakens its figure.
* `window_eq`, `capsOfValid`: the one-word window is the case `K s = bound z (46-s)`, so
  `Cover.coverage` follows (`coverage'`).
* `dir_draw`, `digits_draw`: the turns before 44 and the rank digits of a drawn ticket read
  the drawn coordinates.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The site window at caps `K`, indexed by the date `s`: step `n` is date `46 - n`. -/
def windowK (q : ℕ) (K : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, w => min w (K 46)
  | n+1, w => min w (min (K (46-(n+1)))
      (if w ≤ 1024 then (q + windowK q K n (2*w))/2 else w))

variable {H : Type} [Fintype H] (p : Tapes H)

/-- Caps on the known sites at every date `1 ≤ s ≤ 46`. -/
def Caps (K : ℕ → ℕ) : Prop := ∀ s, 1 ≤ s → s ≤ 46 → (known p s).card ≤ K s

/-- `Wave.span` at caps `K`. -/
theorem spanK (f : FrameOf) {q : ℕ} {K : ℕ → ℕ} (hq : Fintype.card H ≤ q) (cap : Caps p K)
    (n : ℕ) (hn : n ≤ 45) (h : ℕ) (l : ℤ) (w : ℕ) :
    (localKnown p f (46-n) h l w).card ≤ windowK q K n w := by
  induction n generalizing h l w with
  | zero =>
    rw [windowK]
    exact le_min (atMost ..) ((card_le_card (filter_subset _ _)).trans (cap 46 (by norm_num) le_rfl))
  | succ n ih =>
    rw [windowK]
    refine le_min (atMost ..) (le_min ((card_le_card (filter_subset _ _)).trans
      (cap _ (by omega) (by omega))) ?_)
    split
    · rename_i small
      have e := localStep p f (46-(n+1)) h l w (by omega) (by omega)
      rw [show 46-(n+1)+1=46-n by omega,show (2:ℤ)*w=((2*w:ℕ):ℤ) by simp] at e
      have b := ih (by omega) (h+1) (2*l) (2*w)
      omega
    exact atMost ..

variable {p}

/-- `Wave.vacancies` at caps `K`. -/
theorem vacanciesK {f : FrameOf} {q t h w : ℕ} {l : ℤ} {K : ℕ → ℕ}
    (hq : Fintype.card H ≤ q) (cap : Caps p K) (time : t+h ≤ 46)
    (pos : 0<t+h) (hw : w ≤ 2049)
    (A : Finset ℤ) (sub : A ⊆ Ico l (l+w))
    (e : ∀ x ∈ A, f.openSite p t (46-t) h x) :
    A.card ≤ windowK q K (46-(t+h)) w := by
  have get (x : ℤ) (hx : x ∈ A) : ∃ y, f.atSite h y x ∧ Joined p (46-(t+h)) (t+h) y := by
    obtain ⟨y,a,b,_⟩ := e x hx
    exact ⟨y,a,by rw [show 46-(t+h)=46-t-h by omega];exact b⟩
  choose! y b c using get
  have u := spanK p f hq cap (46-(t+h)) (by omega) h l w
  rw [show 46-(46-(t+h))=t+h by omega] at u
  refine le_trans (card_le_card_of_injOn y ?_ ?_) u
  · intro x hx
    obtain ⟨i,j⟩ := mem_Ico.mp (sub hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,c x hx⟩,x,i,j,b x hx⟩
  intro x hx r hr eq
  have s := b x hx
  rw [eq] at s
  have m : Geometry.same x r := Eq.trans (Eq.symm s) (b r hr)
  obtain ⟨i,j⟩ := mem_Ico.mp (sub hx)
  obtain ⟨k,d⟩ := mem_Ico.mp (sub hr)
  rcases lt_trichotomy x r with a|a|a
  · exact (different a (by omega) m).elim
  · exact a
  exact (different a (by omega) m.symm).elim

/-- The one-word window is the window at caps `bound z (46 - s)`. -/
theorem window_eq (q z : ℕ) : ∀ n, n ≤ 46 → ∀ w,
    window q z n w = windowK q (fun s => bound z (46-s)) n w
  | 0, _, w => by simp [window, windowK]
  | n+1, hn, w => by
    rw [window, windowK, window_eq q z n (by omega) (2*w)]
    simp only [show 46-(46-(n+1)) = n+1 by omega]

/-- A valid wave word supplies caps. -/
theorem capsOfValid {q z : ℕ} (hq : Fintype.card H ≤ q) (v : valid q z) :
    Caps p (fun s => bound z (46-s)) := by
  intro s lo hi
  have g := globalCap p hq v (46-s) (by omega)
  rwa [show 46-(46-s) = s by omega] at g

#print axioms spanK
#print axioms vacanciesK
#print axioms window_eq
#print axioms capsOfValid
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave

namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {H : Type} [Fintype H] (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)

/-- At most `windowK q K (36-t) 256` depth-eight indices of the outer child are unblocked. -/
theorem open_countK (t : ℕ) (ht : t ≤ 36) (ok : Valid p w u v t) (un : Unres p w u v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) {q : ℕ} {K : ℕ → ℕ} (hq : Fintype.card H ≤ q)
    (cap : Wave.Caps p K) :
    (unblocked p f (t+2)).card ≤ Wave.windowK q K (36 - t) 256 := by
  obtain ⟨J, nV⟩ := claim1 p w u v t (by omega) ok un nD nO
  rw [← hf] at J nV
  have e : 36 - t = 46 - (t + 2 + 8) := by omega
  rw [e]
  refine Wave.vacanciesK (p := p) (f := f) (h := 8) hq cap (by omega) (by omega) (by norm_num) _
    (filter_subset _ _) ?_
  intro x hx
  obtain ⟨hx1, hb⟩ := mem_filter.mp hx
  obtain ⟨lo, hi⟩ := mem_Ico.mp hx1
  have s : (8 : ℕ) ≤ 44 - t := by omega
  have fr := FrameOf.frontier f p (t+2) J nV 8 s x lo (by simpa [Geometry.size] using hi)
  rw [show 46 - (t+2) = 44 - t by omega]
  exact fr.resolve_left hb

/-- Coverage `c_t` at caps `K`: at least `256 - W_K(t+10, 256)` depth-eight indices of the outer
child are covered by markers. -/
theorem coverageK (t : ℕ) (ht : t ≤ 36) (ok : Valid p w u v t) (un : Unres p w u v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) {q : ℕ} {K : ℕ → ℕ} (hq : Fintype.card H ≤ q)
    (cap : Wave.Caps p K) :
    256 ≤ ((Ico (0 : ℤ) 256).filter fun x => f.blocked p (t+2) 8 x).card +
      Wave.windowK q K (36 - t) 256 := by
  have c := open_countK p w u v t ht ok un nD nO f hf hq cap
  have s := card_filter_add_card_filter_not (s := Ico (0 : ℤ) 256)
    (fun x => f.blocked p (t+2) 8 x)
  rw [Int.card_Ico] at s
  unfold unblocked at c
  omega

/-- `coverage` recovered as the case of one wave word. -/
theorem coverage' (t : ℕ) (ht : t ≤ 36) (ok : Valid p w u v t) (un : Unres p w u v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) {q z : ℕ} (hq : Fintype.card H ≤ q)
    (vz : Wave.valid q z) :
    256 ≤ ((Ico (0 : ℤ) 256).filter fun x => f.blocked p (t+2) 8 x).card +
      Wave.window q z (36 - t) 256 := by
  rw [Wave.window_eq q z _ (by omega)]
  exact coverageK p w u v t ht ok un nD nO f hf hq (Wave.capsOfValid hq vz)

#print axioms open_countK
#print axioms coverageK
#print axioms coverage'
end
end Short2755.Primary.RootGame.Alias29.Contacts.Cover

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
variable (k : Fin 3)

/-- A turn before 44 of a drawn ticket is the drawn `Core` bit. -/
theorem dir_draw (z : Core k × Vector11 × Column × Event.Other k) (j : ℕ) (h : j < 44) :
    Event.turn ((draw k).symm z) j = z.1.2 ⟨j, h⟩ := by
  have e := sameDir k ((draw k).symm z) j h
  rw [Equiv.apply_symm_apply] at e
  rw [← e]
  simp only [routeOf, dif_pos h]

/-- The rank digits of a drawn ticket are the drawn `Vector11`. -/
theorem digits_draw (z : Core k × Vector11 × Column × Event.Other k) :
    (Paths.splitRanks ((draw k).symm z).2).1 = z.2.1 :=
  congrArg (fun y => y.2.1) ((draw k).apply_symm_apply z)

#print axioms dir_draw
#print axioms digits_draw
end
end Short2755.Primary.RootGame.Alias29.Reentry
