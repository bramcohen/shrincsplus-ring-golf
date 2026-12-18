import Uniform2754OrdinaryHistoryProbeRimPost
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

local instance rcPostDirectProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {j : J} {c : PhysicalRanks.Column}

omit [Fintype J] in
theorem postDirect (f : frontier w n (a.site (36+n))) (lo : 36+n < t) (hi : t<44)
    {ys : List Bool} (len : ys.length=45-t) :
    serves w ranks a c j (.later t ys) ↔
      a.site t=w.site t ∧
      (a.dir t≠w.dir t ∨ ranks.goal t≤ranks.helper j t) := by
  have l : 36 ≤ t := by omega
  constructor
  · intro h
    have p : Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t := by
      rcases h.2.2.2 with p|p
      · exact p
      exact (serveHit (u:=ranks.helper j) (v:=ranks.goal) f (by omega) l hi len p).resolve_right (fun k => by omega)
    rcases p with ⟨_,m⟩|⟨_,m,k⟩
    · change a.site (t+1)=step (w.site t) (!(w.dir t)) at m
      rw [Path.follows] at m
      obtain ⟨p,q⟩ := postChild f lo (by omega) m
      exact ⟨p,Or.inl (by rw [q];simp)⟩
    change step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t)) at m
    exact ⟨(postChild f lo (by omega) m).1,Or.inr k⟩
  rintro ⟨h,k⟩
  refine ⟨l,hi,len,Or.inl ?_⟩
  by_cases e : a.dir t=w.dir t
  · right
    refine ⟨(),?_,k.resolve_left (not_not.mpr e)⟩
    change step (a.site t) (!(a.dir t))=step (w.site t) (!(w.dir t))
    rw [h,e]
  left
  refine ⟨(),?_⟩
  change a.site (t+1)=step (w.site t) (!(w.dir t))
  have l : a.dir t= !(w.dir t) := by cases p : a.dir t <;> cases q : w.dir t <;> simp_all
  rw [Path.follows,h,l]
omit [Fintype J] in
theorem postGuard {j : J} {c : PhysicalRanks.Column} {i : Fin 4}
    (f : frontier w n (a.site (36+n))) (lo : 36+n < 44) (h : serves w ranks a c j (.last i)) :
    a.site 44=w.site 44 := by
  have cross {b d : Bool} (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) d)) :
      a.site 44=w.site 44 := by
    have u := tapeReach w.site w.dir w.follows 36 (44-36)
    have v := branchStep (w:=w) (t:=44) (b:=b) (by decide) u
    rw [←a.follows] at p
    have q := afterFront f (t:=45) (by omega) (by decide) v p
    rw [a.follows] at q
    exact (postChild f lo (by decide) q).1
  have last {b d e : Bool} (p : step (step (a.site 44) (a.dir 44)) e =
      step (step (w.site 44) b) d) := cross (b:=b) (d:=d) (p ▸ pairStep _ _)
  have side {b d : Bool} (p : step (a.site 44) b = step (w.site 44) d) :=
    (postChild f lo (by decide) p).1
  rw [serves] at h
  unfold Masks.supplies at h
  split at h
  · rcases h with h|⟨h,_⟩ <;> exact last h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact last h
  rcases h with (h|⟨h,_⟩)|h
  · exact side h
  · exact side h
  exact cross h
#print axioms postGuard
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
