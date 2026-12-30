import ReaderMeasureSource2752
import ReaderMeasureFF2752
import Uniform2752ReaderPhysicalFill
import SignLogImage2752

/-! Free-set selection on the capped signer's actual physical families.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.Coupled (Cells fillFree Adaptive dest destFull exchange_fill exchange_sum)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (place_fill_iff)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (Data)
open Uniform2754.Compiler.Tape.ReaderService (SitePlan Lookup)
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

structure Site (V : Type) where
  data : Data sub.sizes V
  plan : SitePlan sub.sizes
  options : DigTab
  opening : Message → Lookup
  genuine : Query → Ans

namespace Site
variable {V : Type} (u : Site V) (j : Column)
abbrev free := u.data.free u.plan u.options u.opening (secret j)
abbrev outside := u.data.outside u.plan u.options u.opening (secret j) u.genuine

theorem install (w : Words (u.free j)) :
    u.data.Installed u.plan u.options u.opening (secret j) u.genuine
      (fillFree (u.outside j) w) := by
  have eq := (place_fill_iff _ _ _ _ (u.data.gd u.plan u.options u.opening) u.genuine
    (u.data.hI u.plan u.options u.opening (secret j) u.genuine)
    (fillFree (u.outside j) w)).mpr (by
      intro q hq
      rw [fillFree,dif_neg hq]
      <;> rfl)
  exact ⟨eq.1.1,eq.1.2.1,eq.1.2.2,eq.2⟩

#print axioms install
end Site

structure Book (d : Draw) (V : Type) where
  aux : d.I → Column → Draw
  site : (a : d.I) → (j : Column) → (aux a j).I → Site V

namespace Book
variable {d : Draw} {V : Type} (B : Book d V) (n : ℕ)
def extension : Extension d :=
  ⟨B.aux,fun a j l => (B.site a j l).free j⟩
abbrev space := B.extension.space

def atIndex (i : B.space.Fine) := B.site i.1 i.2.1 i.2.2
def outside (i : B.space.Fine) := (B.atIndex i).outside i.2.1
def table (b : B.space.Leaf n) := fillFree (B.outside b.1) b.2.1

theorem installed (b : B.space.Leaf n) :
    let u := B.atIndex b.1
    u.data.Installed u.plan u.options u.opening (secret b.1.2.1) u.genuine (B.table n b) :=
  (B.atIndex b.1).install b.1.2.1 b.2.1

theorem read (b : B.space.Leaf n) (q : Cells (B.space.cells b.1)) :
    B.table n b q.val = b.2.1 q := by
  simp only [table,fillFree,dif_pos q.property]

variable (S : ∀ i, Adaptive (A := Ans) (B.space.cells i) n)

theorem after (b : B.space.Leaf n) :
    destFull (S b.1) (B.table n b) b.2.2 =
      fillFree (B.outside b.1) (dest (S b.1) b.2.1 b.2.2) :=
  exchange_fill _ _ _ _

theorem invariant (G : B.space.Fine → (Query → Ans) → ℚ) :
    (∑ b : B.space.Leaf n, B.space.wt n b *
      G b.1 (destFull (S b.1) (B.table n b) b.2.2)) =
      ∑ b : B.space.Leaf n, B.space.wt n b * G b.1 (B.table n b) := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type,Space.wt,table,← mul_sum]
  rw [exchange_sum]

#print axioms installed
#print axioms read
#print axioms after
#print axioms invariant
end Book
end
end Uniform2752.Reader.Prep.Measure
