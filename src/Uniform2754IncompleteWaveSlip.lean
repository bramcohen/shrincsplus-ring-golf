import Uniform2754IncompleteWaveSiteSlot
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
/-- The branch tag keeps two choices distinct even if they use exactly the same names. -/
inductive Slip (n : ℕ) where
  | empty
  | pick (t : Test) (X : Finset (Fin n))
  | scale (c : ℚ≥0) (u : Slip n)
  | side (right : Bool) (u : Slip n)
  | pair (u v : Slip n)

namespace Slip
def names : Slip n → Finset (Fin n)
  | .empty => ∅
  | .pick _ X => X
  | .scale _ u | .side _ u => u.names
  | .pair u v => u.names ∪ v.names

def weight : Slip n → ℚ≥0
  | .empty | .pick _ _ => 1
  | .scale c u => c * u.weight
  | .side _ u => u.weight
  | .pair u v => u.weight * v.weight

def fits (p : Fits n) : Slip n → Prop
  | .empty => True
  | .pick t X => p t X
  | .scale _ u | .side _ u => u.fits p
  | .pair u v => u.fits p ∧ v.fits p

def separate : Slip n → Prop
  | .empty | .pick _ _ => True
  | .scale _ u | .side _ u => u.separate
  | .pair u v => u.separate ∧ v.separate ∧ Disjoint u.names v.names

def pack (z : Σ _ : Slip n, Slip n) := pair z.1 z.2

theorem packInj : Function.Injective (pack (n:=n)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  obtain ⟨rfl,rfl⟩ := pair.inj eq
  rfl
end Slip

def Scheme.slips : Scheme → Finset (Fin n) → Finset (Slip n)
  | .grant, _ => {Slip.empty}
  | .fail, _ => ∅
  | .test t, A => A.powerset.image (.pick t)
  | .scale c u, A => (u.slips A).image (.scale c)
  | .add u v, A => (u.slips A).image (.side false) ∪ (v.slips A).image (.side true)
  | .join u v, A =>
    ((u.slips A).sigma fun s => (v s.names.card).slips (A \ s.names)).image Slip.pack

theorem Scheme.available {S : Scheme} {A : Finset (Fin n)} {z : Slip n}
    (hz : z ∈ S.slips A) : z.names ⊆ A ∧ z.separate := by
  induction S generalizing A z with
  | grant => simp [slips] at hz; subst z; simp [Slip.names,Slip.separate]
  | fail => simp [slips] at hz
  | test t =>
    obtain ⟨X,m,rfl⟩ := mem_image.mp hz
    exact ⟨mem_powerset.mp m,trivial⟩
  | scale c u ih =>
    obtain ⟨_,m,rfl⟩ := mem_image.mp hz
    have sub := ih m
    exact sub
  | add u v ih jh =>
    rcases mem_union.mp hz with h | h
    · obtain ⟨_,m,rfl⟩ := mem_image.mp h
      have sub := ih m
      exact sub
    obtain ⟨_,m,rfl⟩ := mem_image.mp h
    have sub := jh m
    exact sub
  | join u v ih jh =>
    obtain ⟨⟨s,t⟩,m,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b⟩ := mem_sigma.mp m
    obtain ⟨l,e⟩ := ih a
    obtain ⟨r,f⟩ := jh _ b
    exact ⟨union_subset l (r.trans sdiff_subset),e,f,disjoint_sdiff.mono_right r⟩

#print axioms Scheme.available
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
