import Uniform2754OrdinaryHistoryProbeRimTurns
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

local instance rcRespondProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def reacts (w : Path) (b : Center.Word) (d : Draw J) : Probe → Prop
  | .later t _ => along b w t ∧ (turn b t≠w.dir t ∨ ranks.goal t≤ranks.helper d.2 t)
  | .last i => along b w 44 ∧ Masks.supplies
      ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ (endAt w ranks.last) i
  | _ => False

omit [Fintype J] in
theorem acts {b : Center.Word} (d : Draw J) (start : a.site 36=w.site 36)
    (bits : tailBits a 0=b) {q : Probe} (h : required q) :
    serves w ranks (completePath a d.1) d.1 d.2 q ↔ reacts ranks w b d q := by
  have e : (completePath a d.1).site 36=w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36 ≤ 44),start]
  cases q with
  | early | cover => exact False.elim h
  | later t ys =>
    rw [directIff ranks e h.1 h.2.1 h.2.2,alongEq d.1 bits h.2.1.le,turnEq d.1 bits h.1 h.2.1]
    rfl
  | last i =>
    have eq := (aligned e (t:=44) (by decide) (by decide)).trans (alongEq d.1 bits le_rfl)
    have p (g : (completePath a d.1).site 44=w.site 44) :
        endAt (completePath a d.1) (ranks.column d.1) =
        ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ := by
      unfold endAt
      rw [g]
      rfl
    constructor
    · intro h
      have g := guardAt ranks e h
      rw [serves,p g] at h
      exact ⟨eq.mp g,h⟩
    rintro ⟨u,g⟩
    rw [serves,p (eq.mpr u)]
    exact g
#print axioms acts
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
