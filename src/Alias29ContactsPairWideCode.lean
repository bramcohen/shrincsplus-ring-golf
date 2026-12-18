import Alias29ContactsPairWide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {q b u : ℕ} {g : Fin q → Status} {w : Window}
def wideBlock (n E L : ℕ) :=
  let f := fun t => 1 + t*E + t*L
  f 1 ^ (n-min 4 n) * (f 2 ^ (min 4 n-min 2 n) * f 4 ^ min 2 n)
def wideBase (n : ℕ) := 1+wideBlock n 1 1
def wideCode (q n : ℕ) := wideBlock n (wideBase n) (wideBase n^(q+1))

theorem Wide.factor (p : Wide b g) (h : Fits b g w) (E L : ℕ) :
    (∏ j, (1+p.rate j*E+p.rate j*L)) = wideBlock (q-w.k) E L := by
  let f := fun t => 1+t*E+t*L
  let y := fun j => f (p.rate j)
  have l (j) (v : j∈univ \ off b g) : y j=1 := by
    have z := (mem_sdiff.mp v).2
    have n := mt (@p.sub j) z
    have r := mt (@p.small j) n
    simp [y,f,rate,n,r,z]
  have m (j) (v : j∈off b g \ p.A) : y j=f 1 := by
    obtain ⟨s,n⟩ := mem_sdiff.mp v
    have r := mt (@p.small j) n
    simp [y,rate,n,r,s]
  have d (j) (v : j∈p.A \ p.B) : y j=f 2 := by
    obtain ⟨s,n⟩ := mem_sdiff.mp v
    simp [y,rate,s,n]
  have z (j) (v : j∈p.B) : y j=f 4 := by simp [y,rate,v]
  have c : (off b g).card=q-w.k := by
    rw [off,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.k]
  change (∏ j,y j) = _
  rw [←prod_sdiff (subset_univ (off b g)),prod_congr rfl l,prod_const,one_pow,one_mul,
    ←prod_sdiff p.sub,prod_congr rfl m,prod_const,←prod_sdiff p.small,
    prod_congr rfl d,prod_const,prod_congr rfl z,prod_const,card_sdiff_of_subset p.sub,
    card_sdiff_of_subset p.small,p.n,p.m,c]
  rfl

theorem wideCapacity (h : Fits b g w) (hu : Width u) (hb : b<11) :
    Capacity g u b q (wideBase (q-w.k)) (wideCode q (q-w.k)) 2048 := by
  obtain ⟨p⟩ := wideExist h.reach
  refine ⟨by decide,(Fintype.card_fin q).le,fun j _ => p.rate j,?_,?_,?_⟩
  · intro j d
    exact_mod_cast p.entry h.reach hu hb j d
  · rw [wideBase,←p.factor h]
    simp
  exact p.factor h _ _
#print axioms wideCapacity
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
