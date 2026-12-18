import Uniform2754OrdinaryHistoryProbeRimPair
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

variable {J : Type} {r : Atom (entire w)} {j0 : J} {ranks : Ranks J}
  {s u : ℕ} {c : PhysicalRanks.Column}

def future (s : ℕ) : Probe → Prop
  | .later t _ => s ≤ t
  | .last _ => True
  | _ => False

theorem service {q : Probe} (g : report (entire w) a c=some r)
    (lo : s ≤ 36+r.1.val.1.val) (hi : s ≤ 44)
    (h : serves w ranks (completePath a c) c j0 q) (b : future s q) :
    insideFrame w s (36+r.1.val.1.val) r.1.val.2 := by
  have z := present g
  have f : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
    rw [z.2];exact z.1
  have k : r.1.val.1.val ≤ 9 := by omega
  cases q with
  | early | cover => exact False.elim h
  | later t ys =>
    have q' := h
    obtain ⟨l,u,len,_⟩ := q'
    rcases (beforeOrAfter g l u len).mp h with ⟨_,d⟩|⟨l',p⟩
    · rw [←z.2]
      apply pairInside (b:= !(w.dir t)) f k l u.le lo
      change Pair ((completePath a c).site t) (Sibling w t)
      rcases d with ⟨_,m⟩|⟨_,m,_⟩
      · change (completePath a c).site (t+1)=Sibling w t at m
        rw [Path.follows] at m
        exact m ▸ pairStep _ _
      change step ((completePath a c).site t) (!((completePath a c).dir t))=Sibling w t at m
      exact m ▸ pairStep _ _
    change s ≤ t at b
    apply ancestor b (by omega)
    let d := 36+r.1.val.1.val-(t+1)
    have m : 36+r.1.val.1.val=t+1+d := by dsimp [d];omega
    obtain ⟨i,b',e⟩ := within (ys:=ys) (n:=d) (by dsimp [d];omega) (t+1) (Sibling w t)
    rw [m] at p ⊢
    rw [insideFrame,show t+1+d-t=d+1 by omega]
    rw [show Sibling w t=step (w.site t) (!(w.dir t)) by rfl,above] at e
    refine ⟨_,?_,p.trans e⟩
    rw [pow_succ]
    have := smallOffset d (!(w.dir t))
    omega
  | last i =>
    rw [←z.2]
    have last {b d e : Bool} (p :
        step (step ((completePath a c).site 44) ((completePath a c).dir 44)) e =
          step (step (w.site 44) b) d) :=
      guardInside f k lo hi (b:=b) (d:=d) (p ▸ pairStep _ _)
    have side {b d : Bool} (p : step ((completePath a c).site 44) b = step (w.site 44) d) :=
      pairInside f k (u:=44) (b:=d) (by decide) le_rfl lo (p ▸ pairStep _ _)
    rw [serves] at h
    unfold Masks.supplies at h
    split at h
    · rcases h with h|⟨h,_⟩ <;> exact last h
    split at h
    · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact last h
    rcases h with (h|⟨h,_⟩)|h
    · exact side h
    · exact side h
    exact guardInside f k lo hi h
#print axioms service
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
