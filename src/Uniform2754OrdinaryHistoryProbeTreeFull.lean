import Uniform2754OrdinaryHistoryProbeTreeLoop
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

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

def guardSet := (univ : Finset (Fin 4)).image Probe.last
def slots := List.range' 36 8
def full := guardSet ∪ group slots

theorem inSlots (n : ℕ) : n ∈ slots ↔ 36 ≤ n ∧ n < 44 := by
  simp [slots,List.mem_range']
  constructor
  · rintro ⟨i,h,rfl⟩;omega
  intro h
  exact ⟨n-36,by omega,by omega⟩

theorem groupLast (i : Fin 4) (L : List ℕ) : Probe.last i ∉ group L := by
  induction L with
  | nil => simp [group]
  | cons t L ih => simp [group,slot,family,ih]

theorem fullNeed (q : Probe) : q ∈ full ↔ required q := by
  rw [full,mem_union]
  cases q with
  | early t b =>
    have k (L : List ℕ) : Probe.early t b ∉ group L := by
      induction L with
      | nil => simp [group]
      | cons u L ih => simp [group,slot,family,ih]
    simp [guardSet,required,k]
  | cover z =>
    have k (L : List ℕ) : Probe.cover z ∉ group L := by
      induction L with
      | nil => simp [group]
      | cons u L ih => simp [group,slot,family,ih]
    simp [guardSet,required,k]
  | last i => simp [guardSet,required]
  | later t ys => simp [groupMember,inSlots,required,guardSet,and_assoc]

theorem noOverlap : Disjoint guardSet (group slots) := by
  rw [disjoint_left]
  intro q h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact groupLast i _

theorem fullSlots : ∀ u ∈ slots,36 ≤ u ∧ u<44 ∧ slot u ⊆ full := by
  intro u h
  obtain ⟨a,b⟩ := (inSlots _).mp h
  refine ⟨a,b,?_⟩
  intro q hq
  obtain ⟨ys,g,rfl⟩ := mem_image.mp hq
  exact (fullNeed _).mpr ⟨a,b,(memWords _ _).mp g⟩
#print axioms fullNeed
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
