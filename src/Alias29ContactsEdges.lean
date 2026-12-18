import Alias29ContactsMarkDistinct
namespace Short2755.Primary.RootGame.Alias29.Contacts.FrameOf
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 7500
variable {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ}
theorem depthProduct {i h : ℕ} (e : i<h) :
    size h = (2*size i)*size (h-i-1) := by
  rw [←size_succ,←size_add,show i+1+(h-i-1)=h by omega]
theorem edgeLeft {h : ℕ} (l : f.blocked p t h 0) :
    ∃ i < h, ∃ a, f.marker p t i 0 a := by
  obtain ⟨i,e,x,a,m,b⟩ := l
  have z : x=0 := by
    have u := m.1
    by_contra ne
    have p := Int.mul_pos (show 0<2*x-1 by omega) (show 0<size (h-i-1) from size_pos _)
    exact not_lt.mpr b.1 p
  subst x
  exact ⟨i,e,a,m⟩
theorem edgeRight {h : ℕ} (l : f.blocked p t h (size h-1)) :
    ∃ i < h, ∃ a, f.marker p t i (size i) a := by
  obtain ⟨i,e,x,a,m,b⟩ := l
  have z : x=size i := by
    have u := m.2.1
    by_contra ne
    have q := b.2
    rw [depthProduct e] at q
    have g := Int.mul_lt_mul_of_pos_right (show 2*x+1 < 2*size i by omega)
      (show 0<size (h-i-1) from size_pos _)
    omega
  subst x
  exact ⟨i,e,a,m⟩

theorem rootPair {c : Bool} {a : H} (m : f.marker p t 0 c.toNat a) :
    Pair (p.pos a t) (step f.site (f.turnBit c)) := by
  have e := f.stepSite m.2.2 (!c)
  have w := f.stepSite f.zeroSite c
  have r : step f.site (f.turnBit c) = step (p.pos a t) (f.turnBit (!c)) := by
    refine siteUnique w ?_
    have l : Geometry.same (2*(1024+(c.toNat:ℤ))+(!c).toNat) (2*0+(c.toNat:ℤ)) := by
      cases c <;> rfl
    exact Eq.trans e l
  cases u : f.turnBit (!c) <;> rw [u] at r
  · exact Or.inl r
  exact Or.inr r
theorem bothEdges {a b : H}
    (l : f.marker p t 0 0 a) (r : f.marker p t 0 (size 0) b) :
    ∀ d, ∃ j, Pair (p.pos j t) (step f.site d) := by
  have el := rootPair (c:=false) l
  have er := rootPair (c:=true) r
  intro d
  have e : d = f.turnBit false ∨ d = f.turnBit true := by
    cases d <;> cases h : f.reverse <;> simp [turnBit,h]
  rcases e with rfl|rfl
  · exact ⟨_,el⟩
  exact ⟨_,er⟩
theorem edgeLimit {i h : ℕ} {z : ℤ}
    (u : covers i 0 (h+1) z) : z < size h := by
  have w := u.2
  simp only [mul_zero,zero_add,one_mul] at w
  exact lt_of_lt_of_le w (size_mono (by omega))
theorem edgeLimit' {i h : ℕ} {z : ℤ} (e : i<h+1)
    (u : covers i (size i) (h+1) z) : size h ≤ z := by
  have w := u.1
  rw [sub_mul,one_mul,←depthProduct e,size_succ] at w
  have m := size_mono (show h+1-i-1 ≤ h by omega)
  omega

theorem tight {i h : ℕ} (l : i<h+1) (e : size h ≤ size (h+1-i-1)) : i=0 := by
  by_contra n
  have p := size_mono (show h+1-i-1+1 ≤ h by omega)
  rw [size_succ] at p
  have := size_pos h
  omega

theorem forcedEdges {h : ℕ} (s : h ≤ 9)
    {a b : H} {i j : ℕ} (u : i ≤ h) (v : j ≤ h)
    (l : f.marker p t i 0 a) (r : f.marker p t j (size j) b)
    (full : ∀ z, 0 ≤ z → z < size (h+1) → ∃ k < h+1, ∃ x d, f.marker p t k x d ∧
      covers k x (h+1) z ∧ (d=a ∨ d=b)) :
    ∀ d, ∃ g, Pair (p.pos g t) (step f.site d) := by
  have o := size_pos h
  have L := full (size h-1) (by omega) (by rw [size_succ];omega)
  have R := full (size h) (by omega) (by rw [size_succ];omega)
  obtain ⟨k,hk,x,d,m,c,allL⟩ := L
  have i0 : i=0 := by
    rcases allL with rfl|rfl
    · obtain ⟨e,w⟩ := oneMark m l (by omega) (by omega)
      subst k x
      apply tight (h:=h) (by omega)
      have p := c.2
      simp only [mul_zero,zero_add,one_mul] at p
      omega
    · obtain ⟨e,w⟩ := oneMark m r (by omega) (by omega)
      subst k x
      have p := edgeLimit' hk c
      omega
  obtain ⟨k',hk',x',d',m',c',allR⟩ := R
  have j0 : j=0 := by
    rcases allR with rfl|rfl
    · obtain ⟨e,w⟩ := oneMark m' l (by omega) (by omega)
      subst k' x'
      exact (lt_irrefl _ (edgeLimit c')).elim
    · obtain ⟨e,w⟩ := oneMark m' r (by omega) (by omega)
      subst k' x'
      apply tight (h:=h) (by omega)
      have p := c'.1
      rw [sub_mul,one_mul,←depthProduct hk',size_succ] at p
      omega
  subst i j
  exact bothEdges l r
#print axioms forcedEdges
end
end Short2755.Primary.RootGame.Alias29.Contacts.FrameOf
