import Uniform2754OrdinaryHistoryProbeRimFirst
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

local instance rcPrefixProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def bitMenu (w : Path) (t : ℕ) (i : Fin 8) : Finset Bool :=
  if 36+i.val < t then {w.dir (36+i.val)}
  else if 36+i.val = t then {!(w.dir (36+i.val))}
  else univ

theorem turnIndex (b : Center.Word) (i : Fin 8) : turn b (36+i.val)=b i := by
  simp [turn,i.isLt]

theorem firstSet (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) :
    (univ.filter (fun b => firstOff b w=t)) = Fintype.piFinset (bitMenu w t) := by
  ext b
  simp only [mem_filter,mem_univ,true_and,firstIff lo hi,Fintype.mem_piFinset]
  constructor
  · rintro ⟨p,q⟩ i
    unfold bitMenu
    split
    · rename_i h
      rw [mem_singleton,←turnIndex b i]
      exact p _ (by omega) h
    split
    · rename_i h
      rw [mem_singleton,←turnIndex b i,h]
      have d := q.resolve_left (by omega)
      revert d
      cases turn b t <;> cases w.dir t <;> decide
    exact mem_univ _
  intro h
  constructor
  · intro i u v
    have k := h ⟨i-36,by omega⟩
    simp only [bitMenu,Nat.add_sub_of_le u,if_pos v,mem_singleton] at k
    rw [turn,dif_pos (by omega : i-36 < 8)]
    exact k
  by_cases eq : t=44
  · exact Or.inl eq
  right
  have k := h ⟨t-36,by omega⟩
  simp only [bitMenu,Nat.add_sub_of_le lo,lt_self_iff_false,if_false,if_true,mem_singleton] at k
  rw [turn,dif_pos (by omega : t-36 < 8),k]
  simp
#print axioms firstSet
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
