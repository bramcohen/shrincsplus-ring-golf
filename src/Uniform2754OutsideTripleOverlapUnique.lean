import Uniform2754OutsideTripleOverlapTight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
variable {n j : ℕ} {D E : Traffic n} {k : Fin 3} {a : Bucket n} {r : Ticket} {T U : List ℕ}

private theorem centerSub (d : D.Tight j T) (p : D.Live k r a)
    (q : E.Live k r a) (eq : D.times = E.times) (i : Fin n) :
    D.centers i ⊆ E.centers i := by
  intro s hs
  obtain ⟨v,hv,le,c⟩ := d.needed i s hs
  have reach (u g : ℕ) (len : u+g=v) (fromS : s ≤ u) : u∈E.centers i := by
    induction g generalizing u with
    | zero =>
      have h : u=v := by omega
      subst u
      rw [eq] at hv
      rcases q.visit i v hv with used|onTape
      · exact False.elim (used.1 (p.center i v (c v le le_rfl)))
      exact onTape
    | succ g ih =>
      have next := ih (u+1) (by omega) (by omega)
      rcases E.trace i u next with atSite|enter
      · exact atSite
      exact False.elim ((q.land i u enter).1.1 (p.center i u (c u fromS (by omega))))
  exact reach s (v-s) (by omega) le_rfl

private theorem startSub (d : D.Tight j T) (p : D.Live k r a)
    (q : E.Live k r a) (eq : D.times = E.times) (i : Fin n) :
    D.starts i ⊆ E.starts i := by
  intro u hu
  have z := centerSub d p q eq i (d.startsNeeded i u hu)
  rcases E.trace i u z with e|e
  · exact False.elim ((p.land i u hu).1.1 (q.center i u e))
  exact e

theorem Tight.unique (d : D.Tight j T) (e : E.Tight j U) (p : D.Live k r a)
    (q : E.Live k r a) (eq : D.times = E.times) : D=E := by
  have ce : D.centers = E.centers := funext fun i =>
    Subset.antisymm (centerSub d p q eq i) (centerSub e q p eq.symm i)
  have se : D.starts = E.starts := funext fun i =>
    Subset.antisymm (startSub d p q eq i) (startSub e q p eq.symm i)
  rcases D with ⟨⟨dt,_,_⟩,ds,dc,_,_,_⟩
  rcases E with ⟨⟨et,_,_⟩,es,ec,_,_,_⟩
  change dt=et at eq
  change ds=es at se
  change dc=ec at ce
  subst et es ec
  rfl

def Least (D : Traffic n) (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  (∀ i,∀ u∈D.times i,DirectBy k u r (a i)) ∧
  (∀ i,∀ u∈D.times i,∀ l < i,¬DirectBy k u r (a l))

private theorem timeSub (d : D.Tight j T) (e : E.Tight j U) (p : D.Least k r a)
    (q : E.Least k r a) (miss : ∀ t∈U,repair t k n a r) (i : Fin n) :
    D.times i ⊆ E.times i := by
  intro u hu
  rcases e.coverSlot u (d.limitSlot i u hu) with w|⟨l,hl⟩
  · exact False.elim ((miss u w).2 ((witnessIff k u r a).mpr ⟨i,p.1 i u hu⟩))
  rcases lt_trichotomy i l with less|same|more
  · exact False.elim (q.2 l u hl i less (p.1 i u hu))
  · exact same.symm ▸ hl
  exact False.elim (p.2 i u hu l more (q.1 l u hl))

theorem Tight.canonical (d : D.Tight j T) (e : E.Tight j U)
    (p : D.Live k r a) (q : E.Live k r a) (pd : D.Least k r a) (qe : E.Least k r a)
    (mt : ∀ t∈T,repair t k n a r) (mu : ∀ t∈U,repair t k n a r) : D=E := by
  apply d.unique e p q
  exact funext fun i => Subset.antisymm (timeSub d e pd qe mu i) (timeSub e d qe pd mt i)

#print axioms Tight.unique
#print axioms Tight.canonical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
