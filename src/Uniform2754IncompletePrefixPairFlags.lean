import Uniform2754IncompletePrefixPaired
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

abbrev EdgeFlag := Bool × Bool

def edgeFlag (z : Spot) : EdgeFlag :=
  (decide (z.1 = 10),if z.1 = 10 then decide (z.2 < 512) else decide (z.2 ≠ 0))

def balanced (a : Finset EdgeFlag) :=
  a.Nonempty ∧ ∀ b, (false,b) ∈ a ↔ (true,b) ∈ a

def chosen (l : List Spot) (s : Finset Spot) := GapEdges.sources l s ∪ s

variable {l : List Spot} {s : Finset Spot}

theorem edgeDirection {t z : Spot} (hz : z.1 = 10) (h : GapEdges.sideOf t z) :
    edgeFlag t = (false,decide (z.2 < 512)) ∧ edgeFlag z = (true,decide (z.2 < 512)) := by
  have pos := size_pos t.1
  have lt := h.1
  have eq : t.2 ≠ 0 ↔ z.2 < 512 := by
    rcases h.2 with a | a <;> omega
  simp [edgeFlag,hz,show t.1 ≠ 10 by omega,eq]

theorem flagMem (ok : GapEdges.legal l s) (b d : Bool) :
    (b,d) ∈ (chosen l s).image edgeFlag ↔ ∃ z ∈ s, decide (z.2 < 512) = d := by
  constructor
  · intro h
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    rcases mem_union.mp hu with src|ret
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp src
      obtain ⟨age,_,side⟩ := ok.2.2 z hz
      rw [(edgeDirection age side).1] at eq
      exact ⟨z,hz,congrArg Prod.snd eq⟩
    obtain ⟨age,_,side⟩ := ok.2.2 u ret
    rw [(edgeDirection age side).2] at eq
    exact ⟨u,ret,congrArg Prod.snd eq⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨age,_,side⟩ := ok.2.2 z hz
  obtain ⟨a,c⟩ := edgeDirection age side
  cases b
  · exact mem_image.mpr ⟨_,mem_union.mpr (Or.inl (mem_image_of_mem _ hz)),a⟩
  exact mem_image.mpr ⟨_,mem_union.mpr (Or.inr hz),c⟩

theorem flagBalance (ok : GapEdges.legal l s) (ne : s.Nonempty) :
    balanced ((chosen l s).image edgeFlag) := by
  refine ⟨(show (chosen l s).Nonempty from ne.mono subset_union_right).image _,fun b => ?_⟩
  rw [flagMem ok,flagMem ok]

#print axioms flagBalance
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
