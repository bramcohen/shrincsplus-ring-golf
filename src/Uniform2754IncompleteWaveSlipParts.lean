import Uniform2754IncompleteWaveSlip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
def Test.isEarly : Test → Bool
  | .band _ _ _ w _ => w.e
  | .central _ _ _ => true

namespace Slip

def part (b : Bool) : Slip n → Finset (Fin n)
  | .empty => ∅
  | .pick t X => if t.isEarly = b then X else ∅
  | .scale _ u | .side _ u => u.part b
  | .pair u v => u.part b ∪ v.part b

theorem parts (s : Slip n) : s.part true ∪ s.part false = s.names := by
  induction s with
  | empty => simp [part,names]
  | pick t X => cases e : t.isEarly <;> simp [part,names,e]
  | scale c u ih | side c u ih => exact ih
  | pair u v ih jh =>
    rw [part,part,names,←ih,←jh]
    ac_rfl

theorem subNames (s : Slip n) (b : Bool) : s.part b ⊆ s.names := by
  rw [←s.parts]
  cases b
  · exact subset_union_right
  exact subset_union_left

theorem apartParts {s : Slip n} (ok : s.separate) : Disjoint (s.part true) (s.part false) := by
  induction s with
  | empty => simp [part]
  | pick t X => cases e : t.isEarly <;> simp [part,e]
  | scale c u ih | side c u ih => exact ih ok
  | pair u v ih jh =>
    obtain ⟨a,b,d⟩ := ok
    rw [part,part,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨ih a,d.mono (u.subNames _) (v.subNames _)⟩,
      ⟨d.symm.mono (v.subNames _) (u.subNames _),jh b⟩⟩

theorem sizeParts {s : Slip n} (ok : s.separate) :
    s.names.card = (s.part true).card + (s.part false).card := by
  rw [←s.parts,card_union_of_disjoint (apartParts ok)]

theorem restParts {u v : Slip n} {b : Bool} {E : Finset (Fin n)}
    (dis : Disjoint u.names v.names) (eq : (pair u v).part b = E) :
    u.part b ⊆ E ∧ v.part b = E \ u.part b := by
  have d := dis.mono (u.subNames b) (v.subNames b)
  rw [←eq,part]
  exact ⟨subset_union_left,(union_sdiff_cancel_left d).symm⟩

#print axioms restParts
#print axioms sizeParts
end Slip
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
