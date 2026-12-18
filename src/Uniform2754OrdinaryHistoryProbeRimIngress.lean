import Uniform2754OrdinaryHistoryProbeRimPostService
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

local instance rcIngressProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem entry (x : Site) (b d e : Bool) :
    step (incoming x b) d=step x e ↔ b=e ∧ d= !b := by
  rw [Fin.ext_iff]
  cases b <;> cases d <;> cases e <;> simp [incoming,step] <;> omega

theorem toTarget {b : Bool} (e : a.site t=incoming (w.site t) b) :
    a.site (t+1)=w.site (t+1) ↔ b=w.dir t ∧ a.dir t= !b := by
  rw [a.follows,w.follows,e,entry]

omit [Fintype J] in
theorem atEntry {j : J} {c : PhysicalRanks.Column} {b : Bool}
    (f : frontier w n (a.site (36+n))) (time : t=36+n) (hi : t<44)
    (e : a.site t=incoming (w.site t) b)
    {ys : List Bool} (len : ys.length=45-t) :
    serves w ranks a c j (.later t ys) ↔
      b= !(w.dir t) ∧ (a.dir t= !b ∨ ranks.goal t ≤ ranks.helper j t) := by
  have lo : 36 ≤ t := by omega
  have u : serves w ranks a c j (.later t ys) ↔
      Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t := by
    refine ⟨fun p => ?_,fun p => ⟨lo,hi,len,Or.inl p⟩⟩
    rcases p.2.2.2 with g|g
    · exact g
    exact (serveHit (u:=ranks.helper j) (v:=ranks.goal) f (by omega) lo hi len g).resolve_right (fun k => by omega)
  rw [u]
  have z : Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t ↔
      a.site (t+1)=step (w.site t) (!(w.dir t)) ∨
      (step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t)) ∧ ranks.goal t≤ranks.helper j t) :=
    ⟨fun p => p.imp (fun h => h.choose_spec) (fun h => h.choose_spec),
      fun p => p.imp (fun h => ⟨(),h⟩) (fun h => ⟨(),h⟩)⟩
  rw [z,a.follows,e,entry,entry]
  cases b <;> cases a.dir t <;> cases w.dir t <;> simp
#print axioms atEntry
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
