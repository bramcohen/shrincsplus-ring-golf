import Uniform2754SmallPinUse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Contacts.Path} {t c h : ℕ}

theorem splitSite (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+size c)) (early : c ≤ 1) :
    a.site (t+c) ≠ p.site (t+c) := by
  intro r
  obtain ⟨y,g,l,u⟩ := branch (t:=t) (c:=0) start (Nat.zero_le c)
  simp only [Nat.sub_zero,mul_one] at l u
  have b : size c ≤ 2 := (size_mono early).trans (by decide)
  have m := size_pos c
  rw [r] at e
  unfold FrameOf.atSite Geometry.same at e g
  exact different (show y < 1024+size c by omega) (by omega) (g.symm.trans e)

theorem dichotomy (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+size c)) (early : c ≤ 1)
    (use : Pair (a.site (t+c)) (Sibling p (t+c))) :
    ∀ h, c < h → h ≤ 8 → ¬CanUse p a t h := by
  intro h lt sm hit
  have v := (necessary start e early sm hit).2 (c+1) (by omega) lt
  rw [←Nat.add_assoc,a.follows,p.follows] at v
  apply splitSite start e early
  exact pairParent (b:=p.dir (t+c)) (by rw [←v]; exact pairStep _ _) use

variable {k : Fin 3} {n j : ℕ} {r : Ticket} {A : Bucket n} {v : Names n}

def fromSlot (k : Fin 3) (A : Bucket n) (r : Ticket) (j : ℕ) (i : Fin n) :=
  Pair ((Event.path k (A i)).site j) (Sibling (Event.path k r) j)

def outside (v : Names n) (k : Fin 3) (A : Bucket n) (r : Ticket) (j : ℕ) :=
  ∃ i, (∀ s, i ≠ v.2 s) ∧ fromSlot k A r j i

theorem pairUse {i : Fin n} (m : fromSlot k A r (j+1+h) i) :
    CanUse (Event.path k r) (Event.path k (A i)) (j+1) h := by
  rcases m with m|m
  · exact ⟨false,!((Event.path k r).dir (j+1+h)),m.symm⟩
  · exact ⟨true,!((Event.path k r).dir (j+1+h)),m.symm⟩
theorem fallback (pin : pins j k A r v) (sm : h ≤ 8)
    (d : Direct (Event.tapes k A) (Event.path k r) (Event.digits ∘ A) (Event.digits r) (j+1+h))
    (no : ¬outside v k A r (j+1+h)) : fromSlot k A r (j+1+h) (v.2 2) := by
  have ex : ∃ i, fromSlot k A r (j+1+h) i := by
    rcases d with ⟨i,u⟩|⟨i,u,_⟩
    · refine ⟨i,?_⟩
      change (Event.path k (A i)).site ((j+1+h)+1) = _ at u
      rw [Path.follows] at u
      unfold fromSlot
      rw [←u]
      exact pairStep _ _
    · refine ⟨i,?_⟩
      unfold fromSlot
      rw [←u]
      exact pairStep _ _
  obtain ⟨i,u⟩ := ex
  by_cases m : ∃ s, i=v.2 s
  · obtain ⟨s,rfl⟩ := m
    have t := threePins pin sm
    fin_cases s
    · exact False.elim (t.1 (pairUse u))
    · exact False.elim (t.2.1 (pairUse u))
    · exact u
  exact False.elim (no ⟨i,fun s e => m ⟨s,e⟩,u⟩)

theorem extra (pin : pins j k A r v) (pos : 0 < h) (sm : h ≤ 8)
    (first : Direct (Event.tapes k A) (Event.path k r) (Event.digits ∘ A) (Event.digits r) (j+1))
    (again : Direct (Event.tapes k A) (Event.path k r) (Event.digits ∘ A) (Event.digits r) (j+1+h)) :
    outside v k A r (j+1) ∨ outside v k A r (j+1+h) := by
  by_contra! bad
  have e := fallback (h:=0) pin (by decide) first bad.1
  have m := fallback pin sm again bad.2
  have z := (((admission k j r A v).mp pin).2 (v.2 2)).2.2 rfl
  have atZero := ((threePins (h:=0) pin (by decide)).2.2 (pairUse (j:=j) (h:=0) e)).1
  have hz : Triple.near v.1 = 0 := by omega
  unfold FrameOf.marker at z
  rw [hz] at z
  exact dichotomy (a:=Event.path k (A (v.2 2))) (c:=0) (initial k r j) z.2.2
    (by decide) e h pos sm (pairUse (j:=j) (h:=h) m)
#print axioms extra
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
