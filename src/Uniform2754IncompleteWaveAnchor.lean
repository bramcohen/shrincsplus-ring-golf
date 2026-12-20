import Uniform2754IncompleteWaveLanding
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
variable {k : Fin 3} {B d : ℕ} {r x : Ticket} {w : Role} {price : ℚ}
variable {S : Ticket → Ticket → Prop}

def Anchor (k : Fin 3) (B d : ℕ) (r x : Ticket) (w : Role) :=
  d ≤ w.lag ∧ snapshotRole k B w.lag r x = w ∧ B+w.lag ≤ 45 ∧ (d = 4 → InBand w)

def Anchored (k : Fin 3) (B d : ℕ) (S : Ticket → Ticket → Prop) (price : ℚ) :=
  ∃ P : Role → Prop, MassBound P price ∧
    ∀ r x, S r x → ∃ w, P w ∧ Anchor k B d r x w

theorem Anchor.landing (a : Anchor k B 4 r x w) : Landing k B r x w := by
  obtain ⟨_,eq,hi,band⟩ := a
  refine ⟨⟨?_,?_⟩,hi,band rfl⟩
  · rw [←eq]
    simp only [snapshotRole,(readBitsOk ..).1]
    omega
  rw [←eq]
  exact snapshotVisit _ _

theorem Anchored.observations (h : Anchored k B d S price) :
    MassBound (fun a => ∃ r x, S r x ∧ snapshotRole k B d r x = a) price := by
  obtain ⟨P,base,pick⟩ := h
  apply padCover (k:=k) (B:=B) (d:=d) base
  rintro _ ⟨r,x,m,rfl⟩
  obtain ⟨w,hw,le,eq,hi,_⟩ := pick r x m
  refine ⟨w,hw,by omega,r,x,rfl,?_⟩
  rwa [Nat.add_sub_of_le le]

theorem Anchored.restrict {T : Ticket → Ticket → Prop} (h : Anchored k B d S price)
    (sub : ∀ r x, T r x → S r x) : Anchored k B d T price := by
  obtain ⟨P,base,pick⟩ := h
  exact ⟨P,base,fun r x m => pick r x (sub r x m)⟩

#print axioms Anchor.landing
#print axioms Anchored.observations
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
