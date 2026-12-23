import Uniform2754ChainThreeTransfer
import Alias29PinNested
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {r x : Ticket} {s : Fin 3}

/-- At offsets through eight, the only possible shared marker is on
the right boundary at the very first step. -/
theorem shared {d i e : ℕ} {u v : ℤ} (short : d ≤ 1) (lo : 0 < e) (hi : e+i ≤ 8)
    (a : Partial.markAt (Event.path k x) (Event.path k r) j.val d u)
    (b : Partial.markAt (Event.path k x) (Event.path k r) (j.val+e) i v)
    (out : v ≤ size i / 2) :
    d=1 ∧ u=size d ∧ e=1 ∧ i=0 ∧ v=0 := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e from lo)
  rw [←Nat.add_assoc] at b
  obtain ⟨z,l,t,p⟩ := Partial.nestedCone b (by have := size_pos i; omega)
  have c := Partial.coexist (a:=Event.path k x) (i:=j.val+1) a.2.2 p
  obtain ⟨eq,edge,_⟩ := (laterMarker (by omega) a.1 a.2.1 l t c).resolve_right (by omega)
  have zero : i=0 := by omega
  subst i
  have nn := b.1
  change v ≤ 1 / 2 at out
  exact ⟨by omega,edge,by omega,rfl,by omega⟩

theorem seamSite {f F : FrameOf} {y : Site}
    (one : f.atSite 1 y (1024+size 1))
    (two : F.atSite 0 y (1024+0))
    (within : ∃ z, size 1 ≤ z ∧ z < 2*size 1 ∧ f.atSite 1 F.site z) :
    f.atSite 1 F.site (size 1) := by
  obtain ⟨z,l,u,b⟩ := within
  change 2 ≤ z at l
  change z < 2*2 at u
  cases hf : f.reverse <;> cases hg : F.reverse <;>
    simp [FrameOf.atSite,Geometry.same,orient,hf,hg,size] at one two b ⊢ <;> omega

theorem seamVisit (a : Bucket n) (g : Fin 3 ↪ Fin n) (z : Tape k)
    (pin : pins j.val k a r (s,g)) (eq : Ordinary2754.Triple.near s = 1)
    (b : Partial.markAt (Event.path k (a (g 2))) (Event.path k r) (j.val+1) 0 0) :
    test j (s,g) a r z 1 := by
  have start : (firstFrame k r j.val).atSite (Ordinary2754.Triple.near s)
      ((Event.path k (a (g 2))).site (j.val+1+Ordinary2754.Triple.near s))
      (1024+size (Ordinary2754.Triple.near s)) := pin.2.2.2.2.2
  rw [eq] at start
  have seam := seamSite (F:=Partial.frame (Event.path k r) (j.val+1)) start b.2.2
    (Partial.nextSibling (Event.path k r) j.val 0)
  left; left
  exact samePoint (atNear j s r z 1 eq.ge) seam

theorem fresh {g : Fin 3 ↪ Fin n} {a : Bucket n} {e : ℕ} {z : Tape k}
    (pin : pins j.val k a r (s,g)) (lo : 0 < e) (hi : e ≤ remaining j)
    (miss : ¬test j (s,g) a r z e) (l : Fin n)
    (pos : 0 < Wave.score (firstFrame k r (j.val+e)) (Event.tapes k a)
      (j.val+e+1) (8-e) l) :
    l ∉ Set.range g ∧ (Event.path k (a l)).site (j.val+1+remaining j) ≠
      (Event.path k r).site (j.val+1+remaining j) := by
  obtain ⟨i,lim,v,m,_,_,out⟩ := Wave.chosen pos
  have b : Partial.markAt (Event.path k (a l)) (Event.path k r) (j.val+e) i v := m
  have rem : remaining j ≤ 3 := by unfold remaining; omega
  have bound : e+i ≤ 8 := by omega
  constructor
  · rintro ⟨u,rfl⟩
    fin_cases u
    · have h := shared (d:=Ordinary2754.Triple.far s) (u:=0) (j:=j)
        (by unfold Ordinary2754.Triple.far; split <;> decide) lo bound pin.2.1 b out
      have := size_pos (Ordinary2754.Triple.far s)
      exact (ne_of_lt this) h.2.1
    · have h := shared (d:=1) (u:=1) (j:=j) le_rfl lo bound pin.2.2.1 b out
      exact (by decide : (1:ℤ) ≠ size 1) h.2.1
    have h := shared (d:=Ordinary2754.Triple.near s) (u:=size (Ordinary2754.Triple.near s))
      (j:=j) (by unfold Ordinary2754.Triple.near; split <;> decide) lo bound pin.2.2.2 b out
    obtain ⟨eq,_,rfl,rfl,rfl⟩ := h
    exact miss (seamVisit a g z pin eq b)
  intro centerAt
  rw [show j.val+1+remaining j=j.val+e+1+(remaining j-e) by omega] at centerAt
  have edge := (Partial.returnCenter b (by omega) (by omega) centerAt).2
  have := size_pos i
  omega
#print axioms fresh

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
