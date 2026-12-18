import Alias29WaveSpan
import Alias29CoverOpen
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {q z t h w : ℕ} {l : ℤ}
theorem vacancies (hq : Fintype.card H ≤ q) (v : valid q z) (time : t+h ≤ 46)
    (pos : 0<t+h) (hw : w ≤ 2049)
    (A : Finset ℤ) (sub : A ⊆ Ico l (l+w))
    (e : ∀ x ∈ A, f.openSite p t (46-t) h x) :
    A.card ≤ window q z (46-(t+h)) w := by
  have get (x : ℤ) (hx : x ∈ A) : ∃ y, f.atSite h y x ∧ Joined p (46-(t+h)) (t+h) y := by
    obtain ⟨y,a,b,_⟩ := e x hx
    exact ⟨y,a,by rw [show 46-(t+h)=46-t-h by omega];exact b⟩
  choose! y b c using get
  have u := span p f hq v (46-(t+h)) (by omega) h l w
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
theorem noRun (hq : Fintype.card H ≤ q) (v : valid q z) (time : t+h ≤ 46)
    (pos : 0<t+h) (hw : w ≤ 2049) (fee : window q z (46-(t+h)) w < w) :
    ¬∀ x, l ≤ x → x < l+w → f.openSite p t (46-t) h x := by
  intro a
  have e := vacancies (p:=p) hq v time pos hw (Ico l (l+w)) (Subset.refl _)
    (fun x hx => a x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2)
  exact fee.not_ge (by simpa using e)
#print axioms noRun
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
