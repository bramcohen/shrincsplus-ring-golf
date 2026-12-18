import Uniform2754OrdinaryHistoryProbeRimIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

abbrev StampKey (w : Path) := ↥(entire w)
def stamp (u : StampKey w) := 36+u.val.1.val
def pt (u : StampKey w) := u.val.2
def activeAt (w : Path) (t : ℕ) := univ.filter fun u : StampKey w =>
  t ≤ stamp u ∧ insideFrame w t (stamp u) (pt u)
def primaryAt (w : Path) (t : ℕ) := (activeAt w t).filter fun u => stamp u=t

def departure (w : Path) (t n : ℕ) :=
  mark (Sibling w t) n (offset n (!(w.dir t)))
def exitAt (w : Path) (t : ℕ) := univ.filter fun u : StampKey w =>
  t < stamp u ∧ pt u=departure w t (stamp u-(t+1))

variable {u : StampKey w}
theorem liveMark :
    u ∈ activeAt w t ↔ t ≤ stamp u ∧ insideFrame w t (stamp u) (pt u) := by
  simp [activeAt]
theorem leavesMark :
    u ∈ exitAt w t ↔ t < stamp u ∧ pt u=departure w t (stamp u-(t+1)) := by
  simp [exitAt]
theorem stampLimit (u : StampKey w) : 36 ≤ stamp u ∧ stamp u ≤ 45 := by
  unfold stamp;omega

theorem initial (w : Path) : activeAt w 36=univ := by
  ext u
  rw [liveMark,iff_true_intro (stampLimit u).1,true_and,iff_true_intro (mem_univ u),
    iff_true,insideFrame,stamp,Nat.add_sub_cancel_left]
  obtain ⟨x,⟨z,l,h,g⟩,a⟩ := entireFront w u.val u.property
  have k : z.toNat < 2^u.val.1.val := by
    unfold Geometry.size at h
    exact_mod_cast (show (z.toNat:ℤ)<2^u.val.1.val by omega)
  change AliasSite (pt u) x at a
  have q : (x.val:ℤ) = ((w.site 36).val * (2:ℤ)^u.val.1.val + z) % 2049 := by
    unfold Geometry.same Geometry.size at g
    rw [mul_comm] at g
    omega
  rcases a with a|a
  · refine ⟨z.toNat,k.le,Fin.ext ?_⟩
    simp only [mark]
    unfold Geometry.same at a
    apply Int.ofNat_inj.mp
    push_cast
    omega
  refine ⟨z.toNat+1,k,Fin.ext ?_⟩
  simp only [mark]
  unfold Geometry.same at a
  apply Int.ofNat_inj.mp
  push_cast
  omega
#print axioms initial
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
