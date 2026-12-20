import Uniform2754IncompleteWaveEndTarget
import Uniform2754IncompleteWaveLatePrice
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
namespace Leg

def delay (l : Leg n) (j : Fin n) := if j ∈ l.late then 4 else 0

def returns (l : Leg n) (k : Fin 3) (B : ℕ) (bs : List Bool) (j : Fin n)
    (v : Role) (r x : Ticket) := l.sees k B bs j r x ∧ Landing k (B+4) r x v

def OneBack (k : Fin 3) (n B : ℕ) :=
  ∀ (l : Leg n) (j : Fin n), j ∈ l.touched → j ∈ l.c.Z →
    ∀ (bs : List Bool) (v : Role), Anchored k B (l.delay j) (l.returns k B bs j v)
      (l.point B j * roleMass v)

end Leg
namespace Itinerary
variable {k : Fin 3} {B : ℕ} {i : Itinerary n} {j : Fin n} {w : Shape n} {bs : List Bool}

def realized (i : Itinerary n) (k : Fin 3) (B : ℕ) (bs : List Bool) (w : Shape n)
    (j : Fin n) (r x : Ticket) :=
  ∃ b a, i.matched k B r b ∧ i.Closed k r b a ∧ a.e = w ∧
    readBits r B (44-B) = bs ∧ b j = x

theorem observedFrom (stop : B ≤ 32) {r x : Ticket}
    (h : i.realized k B bs w j r x) :
    bs ++ w.1.drop 8 = readBits r B (46-B) := by
  obtain ⟨b,a,m,c,eq,stem,_⟩ := h
  exact (extTarget stop (show i.extendsEnd k B bs (snapshot k B i.own i.late r b) w from
    ⟨r,b,a,m,c,eq,stem,rfl⟩)).1.symm

theorem anchoredReturn (own : j ∈ i.own)
    (h : Anchored k B (i.first.delay j) (i.realized k B bs w j) (i.point B w j)) :
    MassBound (i.Observed k B bs w j) (i.point B w j) := by
  apply h.observations.restrict
  rintro _ ⟨_,⟨r,b,a,m,c,eq,stem,rfl⟩,rfl⟩
  exact ⟨r,b j,⟨b,a,m,c,eq,stem,rfl⟩,(if_pos own).symm⟩

theorem back32 (pay : Leg.OneBack k n 32) : ReturnBound k n 32 := by
  intro i bs w j own used late D obs
  rcases D.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · rw [empty,sum_empty]
    exact i.pointNN ..
  obtain ⟨_,⟨_,_,_,⟨_,_,_,u⟩,_⟩,_⟩ := obs v hv
  rcases u with ⟨bad,_⟩|⟨_,eq,_⟩
  · omega
  suffices h : Anchored k 32 (i.first.delay j) (i.realized k 32 bs w j) (i.point 32 w j) from
    anchoredReturn own h D obs
  rw [eq] at used late ⊢
  have endMem : j ∈ i.endSet := mem_union_right _ late
  rw [point,if_neg (by decide : ¬32=28),if_pos endMem,one_mul]
  apply (pay i.last j used late (bs ++ w.1.drop 8) (w.2 j)).restrict
  intro r x seen
  have target := observedFrom (by decide : 32 ≤ 32) seen
  obtain ⟨b,a,_,c,rfl,_,rfl⟩ := seen
  exact ⟨⟨b,c.fin.physical,target,rfl⟩,c.landing late⟩

#print axioms back32
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
