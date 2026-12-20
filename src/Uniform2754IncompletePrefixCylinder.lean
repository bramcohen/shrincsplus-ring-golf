import Uniform2754IncompletePrefixReplayView
import Uniform2754IncompletePrefixActual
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
namespace Stem
variable {z : Bucket q × Ticket} {d : ↥(Layout.catalog j k L q)} {s : ↥(snapshots j k q)}

def cylinder (u : Stem q) (z : Bucket q × Ticket) :=
  u.Q z.2 ∧ Uniform2754.HighSource.history u.H z.1

def population (d : ↥(Layout.catalog j k L q)) (z : Bucket q × Ticket) :=
  first j k z ∧ firstFrame k z.2 j.val = d.val.first ∧
    Uniform2754.HighSource.shape k (Event.path k z.2) j.val d.val.marks z.1

theorem identify (e : (primary (d,s)).cylinder z) : snapshot j k z = s.val :=
  recognized.mp ⟨e.1.1,fun i => (e.2 i).1⟩

theorem belongs (e : (primary (d,s)).cylinder z) : population d z := by
  have ft : first j k z := by
    have m := s.property
    obtain ⟨y,hy,eq⟩ := mem_image.mp m
    exact (sameFirst (eq.trans (identify e).symm)).mp (mem_filter.mp hy).2.2
  have frame : firstFrame k z.2 j.val = firstFrame k (Layout.sample d).2 j.val := e.1.2
  refine ⟨ft,frame.trans (Layout.fitsSample d).first,?_⟩
  intro m hm
  unfold matchesAt
  change (firstFrame k z.2 j.val).atSite _ _ _
  rw [frame]
  exact (e.2 m.key).2 m hm rfl

theorem massEq (u : Stem q) : u.mass = probability u.cylinder := by
  have eq (b : Bucket q) (x : Ticket) : Masks.ind (u.cylinder (b,x)) =
      Masks.ind (Uniform2754.HighSource.history u.H b) * Masks.ind (u.Q x) := by
    by_cases h : u.Q x <;> simp [cylinder,Masks.ind,h]
  symm
  rw [probability,avgProd]
  simp_rw [eq,avgTimes]
  unfold mass probability
  rw [←avgTimes]
  exact congrArg avg (funext fun b => mul_comm _ _)

#print axioms belongs
#print axioms massEq
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
