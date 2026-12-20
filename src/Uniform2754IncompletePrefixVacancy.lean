import Uniform2754IncompletePathWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Wave.Cyclic
open _root_.Uniform2754.IncompletePhaseLoss (tighter)

def ResidualCheck (q t h w : ℕ) :=
  ∃ u d, Discount.Book q (Reentry.Ordinary2754.cap q) u d ∧
    Wave.window q u (46-(t+h)) w ≤ tighter q (t+h) w

theorem vacancies {h w : ℕ} {f : FrameOf} {p : Tapes (Fin q)}
    (lo : 4 ≤ q) (hi : q ≤ 28) (c : ResidualCheck q t h w)
    (time : t+h ≤ 45) (pos : 0 < t+h) (small : w ≤ 2049)
    (A : Finset ℤ) (sub : A ⊆ Ico 0 (w:ℤ))
    (e : ∀ x ∈ A, f.openSite p t (46-t) h x) :
    A.card ≤ tighter q (t+h) w := by
  obtain ⟨u,d,book,bound⟩ := c
  have old (i : ℕ) (l : 0 < i) (r : i ≤ 45) : (Wave.known p i).card ≤ Wave.Cyclic.reach u i := by
    have b := (Discount.covered p (by omega) (Reentry.Ordinary2754.forecast q (by omega) hi).limits
      book (46-i) (by omega) (by omega)).1
    rw [show 46-(46-i)=i by omega] at b
    exact b
  have get (x : ℤ) (hx : x ∈ A) : ∃ y, f.atSite h y x ∧ Joined p (46-(t+h)) (t+h) y := by
    obtain ⟨y,a,b,_⟩ := e x hx
    exact ⟨y,a,by rw [show 46-(t+h)=46-t-h by omega];exact b⟩
  choose! y b c using get
  have a := Discount.laterSpan p (t:=0) (n:=46-(t+h)) f old book.1 (by omega) h 0 w
  rw [show 46-(46-(t+h))=t+h by omega] at a
  refine le_trans (card_le_card_of_injOn y ?_ ?_) (a.trans bound)
  · intro x hx
    obtain ⟨i,j⟩ := mem_Ico.mp (sub hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,c x hx⟩,x,i,by omega,b x hx⟩
  intro x hx r hr eq
  have s := b x hx
  rw [eq] at s
  have m : Geometry.same x r := Eq.trans (Eq.symm s) (b r hr)
  obtain ⟨i,j⟩ := mem_Ico.mp (sub hx)
  obtain ⟨k,l⟩ := mem_Ico.mp (sub hr)
  rcases lt_trichotomy x r with v|v|v
  · exact (different v (by omega) m).elim
  · exact v
  exact (different v (by omega) m.symm).elim

#print axioms vacancies
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
