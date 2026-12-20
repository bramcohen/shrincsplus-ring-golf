import Uniform2754IncompleteRankSplit
import Uniform2754HighSourceOrbitFirstRoleRankRate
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
namespace PathBill
abbrev Sample (n : ℕ) := Bucket n × Ticket

def used (t : ℕ) := (t-1)/4+1

structure Past (k : Fin 3) (t : ℕ) (P : Sample n → Prop) : Prop where
  bits : ∀ b, Exposed k t (fun x => P (b,x))
  ranks : ∀ (x y : Ticket) (b c : Bucket n), x.1=y.1 → (∀ j, (b j).1=(c j).1) →
    agree (used t) x.2 y.2 → (∀ j, agree (used t) (b j).2 (c j).2) → P (b,x) → P (c,y)

def extend (k : Fin 3) (t r : ℕ) (P : Sample n → Prop) (z : Sample n) :=
  passed k z.1 (fun x => P (z.1,x)) t r z.2

variable {k : Fin 3} {r : ℕ} {P : Sample n → Prop}

theorem Past.extendTo (m : Past k t P) (le : t ≤ r) (hi : r ≤ 44) :
    Past k r (extend k t r P) := by
  refine ⟨fun b => passedExposed b (m.bits b) le hi,?_⟩
  intro x y b c tx tb ux ub hit
  have mono : used t ≤ used r := by unfold used; omega
  refine ⟨m.ranks x y b c tx tb (fun i h => ux i (h.trans_le mono))
    (fun j i h => ub j i (h.trans_le mono)) hit.1,?_⟩
  intro u l h
  exact (validStay k x y b c tx tb ux ub (i:=u) (by unfold used; omega)).mp (hit.2 u l h)

#print axioms Past.extendTo
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
