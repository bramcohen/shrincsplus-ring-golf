import Uniform2754IncompleteWaveModal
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
open _root_.Uniform2754.IncompleteSlots (slotsOf)
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n}

structure Stage (n : ℕ) where
  x : Fin n → Choice
  M : ℕ
  good : Bool

namespace Stage
variable (u : Stage n)
def centers := Terminal.prior univ u.x false
def fresh := Terminal.added univ u.x false
def owners := Terminal.active univ u.x
def survivors := Terminal.liveSet u.owners u.x

structure Valid : Prop where
  legal : Terminal.legal u.centers u.fresh false u.x
  off : Terminal.supported u.owners u.x
  bound : u.M < 16
  state : maskState u.owners u.x u.M
  flag : u.good = true ↔ clearSlots u.fresh u.x u.M

theorem split : u.centers ∪ u.fresh = u.owners ∧ Disjoint u.centers u.fresh :=
  activeDecomp univ u.x false

def draw (p : Tapes (Fin n)) (w : Path) (B : ℕ) (pen : ℚ≥0) (K : Finset (Fin n) → ℚ≥0) :=
  (repairs capacity28 B 28 pen u.good u.M u.owners.card).draw (siteTest p w B) u.ownersᶜ K
end Stage

theorem physicalWord (small : n ≤ 28) (branch : B = 28 ∨ B = 32)
    (regular : Event.regular k b r) :
    ∃ u : Stage n, u.Valid ∧ modelsAt k r b univ B u.x ∧
      (∀ a ∈ u.owners, (u.x a).2 = physicalMask (B/4) r (b a)) ∧
      ∀ pen K, (∀ X ⊆ u.ownersᶜ, earlier (Event.tapes k b) (Event.path k r) B (slotsOf u.M) X →
        1 ≤ K X) → 1 ≤ u.draw (Event.tapes k b) (Event.path k r) B pen K := by
  have hw : B/4 < 11 := by omega
  have lim (a : Fin n) : physicalMask (B/4) r (b a) < 16 := by
    simp only [physicalMask,dif_pos hw]
    exact _root_.Uniform2754.IncompleteLaw.cmpMask_lt _ _
  let m : MaskRow (univ : Finset (Fin n)) := fun a => ⟨_,lim a.val⟩
  obtain ⟨x,M,h⟩ := wordWitness (B:=B) (k:=k) (r:=r) (b:=b) (w:=B/4)
    (m:=m) (by omega) hw (fun _ => rfl)
  rw [show 4*(B/4) = B by omega] at h
  let u : Stage n := ⟨x,M,decide (clearSlots (Terminal.added univ x false) x M)⟩
  have flag : u.good = true ↔ clearSlots u.fresh u.x u.M := decide_eq_true_iff
  refine ⟨u,⟨activeLegal (s:=univ) (x:=x) false (fun i m => ⟨(h.models i m).1,h.small i m⟩),
    h.off,h.bound,h.state,flag⟩,h.models,?_,?_⟩
  · exact fun a ha => (h.align ⟨a,mem_univ _⟩ ha).symm
  exact actualWordDraw small branch regular h flag.mp

#print axioms physicalWord
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
