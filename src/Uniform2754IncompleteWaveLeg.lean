import Uniform2754IncompleteWaveEntryFee
import Uniform2754IncompleteWaveSparse
import Uniform2754IncompleteWaveTransfer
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
open _root_.Uniform2754.IncompleteRows (blocks)
open _root_.Uniform2754.IncompleteBlockFold (Group)
open _root_.Uniform2754.IncompleteSlots (groupOf)

def bandGroup (B d : ℕ) : Group :=
  if d ≤ 5 then groupOf capacity28 B 28 29 0 5 3
  else if d ≤ 12 then groupOf capacity28 B 28 29 6 12 8
  else groupOf capacity28 B 28 29 13 29 15

theorem bandMem (B d : ℕ) : bandGroup B d ∈ _root_.Uniform2754.IncompleteSlots.groups capacity28 B 28 29 := by
  unfold bandGroup
  split_ifs <;> simp only [_root_.Uniform2754.IncompleteSlots.groups,List.mem_cons,List.not_mem_nil,or_false] <;> tauto

theorem bandRange (B d : ℕ) (le : d ≤ 28) :
    (bandGroup B d).lo ≤ d ∧ d ≤ (bandGroup B d).hi := by
  unfold bandGroup
  split_ifs <;> simp only [groupOf] <;> omega

structure Leg (n : ℕ) where
  u : Stage n
  z : Slip n
  c : Transfer n
  owners : c.O = u.owners
  live : c.I = u.survivors
  repairs : c.W = z.names

namespace Leg
variable (l : Leg n)

def early := l.u.centers ∪ (l.u.fresh ∪ l.z.part true)
def late := l.z.part false ∪ (l.c.X ∪ l.c.kept)
def oldest (B : ℕ) := if B = 28 then l.c.kept else ∅
def group (B : ℕ) := bandGroup B l.c.Z.card
def pen (B : ℕ) := penaltyFor (l.group B)

structure Valid (B : ℕ) : Prop where
  stage : l.u.Valid
  choice : l.z ∈ l.u.choices B (l.pen B)

def index (B : ℕ) : BlockIndex n :=
  ⟨l.group B,l.u.owners.card,l.u.good,l.u.M,l.u.monomial B (l.pen B) l.z l.c.reused,
    l.c.X.card,l.c.kept.card,l.z.part true,l.z.part false,l.c.X,l.u.survivors.card⟩

theorem repairSub : l.c.reused ⊆ l.z.names := l.repairs ▸
  (show l.c.reused ⊆ l.c.W from inter_subset_right)

theorem ordinarySub : l.c.ordinary ⊆ l.u.departed := by
  rw [Stage.departed,←l.owners,←l.live]
  exact l.c.departed

theorem groupRange (B : ℕ) (small : n ≤ 28) :
    (l.group B).lo ≤ l.c.Z.card ∧ l.c.Z.card ≤ (l.group B).hi := by
  have u := l.c.nextCapacity small
  exact bandRange B _ (by omega)

theorem monMem {B : ℕ} (small : n ≤ 28) (ok : l.Valid B) (pos : l.z.fixed l.c.reused ≠ 0) :
    (l.index B).v ∈ (l.group B).mons l.u.good l.u.M l.u.owners.card := by
  obtain ⟨lo,hi,eq⟩ := groupFor (bandMem B l.c.Z.card)
  change l.group B = groupOf capacity28 B 28 29 lo hi (l.pen B) at eq
  rw [eq]
  exact l.u.sparse small ok.choice l.repairSub pos lo hi

theorem tailEq (B : ℕ) (small : n ≤ 28) :
    (l.index B).tailFee (blocks B) (nextTable B) l.c.ordinary =
      l.c.X.card.factorial * (nextTable B ⟨l.c.I.card,l.c.X.card,l.c.Z.card,0,0⟩ *
        l.c.Z.card.factorial) := by
  have cap : 28 ≤ (blocks B).cap := by unfold blocks; split <;> exact Nat.le_succ _
  have h := l.groupRange B small
  have price := l.c.nextPrice (blocks B) (l.group B) small cap h.1 h.2 (nextTable B)
  rw [l.live] at price ⊢
  exact congrArg (fun q : ℚ≥0 => (l.c.X.card.factorial : ℚ≥0) * q) price

#print axioms monMem
#print axioms tailEq
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
