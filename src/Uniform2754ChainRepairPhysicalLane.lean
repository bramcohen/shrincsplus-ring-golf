import Uniform2754HighSourceRollingRecurrence
import Uniform2754ChainRepairPhysicalStripMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}
variable {x : Chart n} {U : Finset (Bin n)}

def Strip.scale (t : Strip) : ℚ := (perm t.sizes:ℚ) * t.w.fresh.factorial

def Strip.block (t : Strip) := {t.w with marker:=t.w.marker/t.scale}

theorem blockValid {t : Strip} (v : t.w.valid) : t.block.valid := by
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,div_nonneg v.2.2.2.2 ?_⟩
  unfold Strip.scale
  positivity

abbrev Slots := ℕ × ℕ × ℕ

def ranges (p : Census) := range (p.b+1) ×ˢ range (p.c+1) ×ˢ range (p.d+1)
def index (y : Anonymous) : Slots := (y.j,y.r,y.k)
def part (s : ℕ) (t : Strip) (p a : Census) (i : Slots) :=
  Rolling.weight p.b p.c p.d i.1 i.2.1 i.2.2 *
    Rolling.advance (decide (s=32)) t.block p a i.1 (i.2.1+i.2.2)

theorem part_nn {t : Strip} (v : t.w.valid) (s : ℕ) (p a : Census) (i : Slots) :
    0≤part s t p a i := by
  refine mul_nonneg ?_ (advanceNN _ (blockValid v) _ _ _ _)
  unfold Rolling.weight
  positivity

theorem part_eq {y : Anonymous} (h : y.live g q f s M z) :
    y.strip.w.valid ∧ index y∈ranges y.P ∧ y.cost s=part s y.strip y.P (census z) (index y) := by
  obtain ⟨x,⟨b,hb,rfl⟩,rfl⟩ := h
  obtain ⟨v,m,z',r,k⟩ := chartLaw hb
  let x := chart g s b
  let t := (anon z x).strip
  refine ⟨v,?_,?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le m.2.1),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le r),mem_range.mpr (Nat.lt_succ_of_le k)⟩⟩
  have ok : Rolling.admissible t.block x.P x.j (x.r+x.k) ∧
      Rolling.changed (decide (s=32)) t.block x.P x.j (x.r+x.k)=census z := ⟨m,z'⟩
  change (anon z x).cost s=part s t x.P (census z) (x.j,x.r,x.k)
  unfold part Rolling.advance
  rw [if_pos ok]
  simp only [Anonymous.cost,localFee,Rolling.release,Rolling.Block.departures,Rolling.Block.opened,Strip.block,Strip.scale,t,anon]
  ring
#print axioms part_eq
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

