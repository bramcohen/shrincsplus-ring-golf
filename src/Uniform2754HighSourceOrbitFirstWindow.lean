import Uniform2754HighSourceOrbitFirstScreen
import Uniform2754HighSourceOrbitArea
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
variable {q z u d t h w : ℕ} {l : ℤ}
theorem spanFirst (p : Tapes (Fin q)) (f : FrameOf) (v : valid q z) (bill : Book q z u d) (n : ℕ) (hn : n ≤ 45)
    (h : ℕ) (l : ℤ) (w : ℕ) :
    (localKnown p f (46-n) h l w).card ≤ window q u n w := by
  induction n generalizing h l w with
  | zero =>
    rw [window]
    exact le_min (atMost ..) ((card_le_card (filter_subset _ _)).trans ((finalSize p).trans ((Fintype.card_fin q).le.trans bill.1)))
  | succ n ih =>
    rw [window]
    refine le_min (atMost ..) (le_min ((card_le_card (filter_subset _ _)).trans ((covered p v bill _ (by omega) hn).1)) ?_)
    split
    · rename_i small
      have e := localStep p f (46-(n+1)) h l w (by omega) (by omega)
      rw [show 46-(n+1)+1=46-n by omega,show (2:ℤ)*w=((2*w:ℕ):ℤ) by simp] at e
      have b := ih (by omega) (h+1) (2*l) (2*w)
      rw [Fintype.card_fin] at e
      omega
    exact atMost ..

variable {p : Tapes (Fin q)} {f : FrameOf}
theorem vacanciesFirst (v : valid q z) (bill : Book q z u d) (time : t+h ≤ 46)
    (pos : 0<t+h) (hw : w ≤ 2049)
    (A : Finset ℤ) (sub : A ⊆ Ico l (l+w))
    (e : ∀ x ∈ A, f.openSite p t (46-t) h x) :
    A.card ≤ window q u (46-(t+h)) w := by
  have get (x : ℤ) (hx : x ∈ A) : ∃ y, f.atSite h y x ∧ Joined p (46-(t+h)) (t+h) y := by
    obtain ⟨y,a,b,_⟩ := e x hx
    exact ⟨y,a,by rw [show 46-(t+h)=46-t-h by omega];exact b⟩
  choose! y b c using get
  have u := spanFirst p f v bill (46-(t+h)) (by omega) h l w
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
#print axioms vacanciesFirst
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
theorem unpaidFirst {u d : ℕ} (bill : Wave.Cyclic.Book n (cap n) u d) (lo : 29 ≤ n) (hi : n ≤ 77) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    (unpaid f p t h g).card ≤ Wave.residual n u t h (g*size h).toNat := by
  have frontier (x : ℤ) (m : x∈unpaid f p t h g) : f.openSite p t (46-t) h x := by
    obtain ⟨hy,u⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_Ico.mp hy
    exact (Many.frontier f p t g r h (by omega) x a b).resolve_left u
  have late : (unpaid f p t h g).card ≤ Wave.residual n u t h (g*size h).toNat := by
    rw [Wave.residual]
    split
    · rename_i last
      have z : unpaid f p t h g=∅ := by
        apply eq_empty_of_forall_notMem
        intro x m
        obtain ⟨_,_,e,b⟩ := frontier x m
        rw [show 46-t-h=0 by omega,Contacts.Joined] at e
        exact b e
      simp [z]
    apply Wave.Cyclic.vacanciesFirst (f:=f) (p:=p) (t:=t) (h:=h) (l:=0) (w:=(g*size h).toNat)
      (forecast n lo hi).valid bill time (by omega) (by omega) _ _ frontier
    rw [zero_add,Int.toNat_of_nonneg (Int.mul_pos hg (size_pos h)).le]
    exact filter_subset _ _
  exact late
theorem occupancyFirst {u d : ℕ} (bill : Wave.Cyclic.Book n (cap n) u d) (lo : 29 ≤ n) (hi : n ≤ 77) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    (g*size h).toNat-Wave.residual n u t h (g*size h).toNat ≤
      ∑ i,(allotment f p t h g i).card := by
  have late := unpaidFirst bill lo hi l r hg time sites
  have u := area (f:=f) (p:=p) (g:=g) (t:=t) (h:=h)
  omega
#print axioms occupancyFirst
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
