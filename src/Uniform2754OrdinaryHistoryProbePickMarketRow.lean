import Uniform2754OrdinaryHistoryProbePickPhysicalMean
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum

structure BatchData (p : X → Path) (w : Path) (r : H → Choice) (b : H → Run) where
  u : ℕ
  key : X → Fin u
  S : H → Finset X
  V : H → Finset X
  Z : H → Finset X
  g : H → Status
  M : H → ℚ
  A : H → ℚ
  N : H → ℚ
  hu : Width u
  hw : (w.site 0).val < u
  old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j)
  sv : ∀ j,V j ⊆ S j
  nv : ∀ j,(V j).Nonempty
  sz : ∀ j,Z j ⊆ V j
  nz : ∀ j,(Z j).Nonempty
  mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j)
  mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j)
  mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j)
  next : ∀ j,Paired.History p key w (Z j) 9 (N j)
    (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j)

namespace BatchData
variable (a : BatchData p w r b)
def v := Wide.plainAfter (afterwards 7 a.g defer r) 8 b (fun _ => true)
abbrev Live := {j : H // (a.v j).live=true}
abbrev Away := {j : H // ¬(a.v j).live=true}

def indexing : a.Live ⊕ Fin (Fintype.card a.Away) ≃ H :=
  (Equiv.sumCongr (Equiv.refl a.Live) (Fintype.equivFin a.Away).symm).trans
    (Equiv.sumCompl (fun j : H => (a.v j).live=true))

def centers (j : a.Live) : Center.Row p w where
  pool := a.Z j.val
  M := a.N j.val
  center x hx := ((a.next j.val).1 x hx).mpr j.property
  cap := by
    have e : a.v j.val=.centered := by
      have h := j.property
      cases eq : a.v j.val <;> simp [eq,Status.live] at h ⊢
    have n : Paired.History p a.key w (a.Z j.val) 9 (a.N j.val) (a.v j.val) := a.next _
    rw [e] at n
    exact n.2

theorem noDark (j : a.Live) : a.indexing (.inl j) ∉ eligibleLate b := by
  intro h
  exact Bool.noConfusion (j.property.symm.trans (darkAway a.mz a.nz a.next j.val h))

def labels (k : Fin (Fintype.card a.Away)) := a.indexing (.inr k)

theorem noncenter (k) : (a.v (a.labels k)).live=false :=
  Bool.eq_false_iff.mpr ((Fintype.equivFin a.Away).symm k).property

theorem exhaustive (j : H) (hj : (a.v j).live=false) : ∃ k,a.labels k=j := by
  obtain ⟨i,rfl⟩ := a.indexing.surjective j
  cases i with
  | inl j => exact Bool.noConfusion (j.property.symm.trans hj)
  | inr k => exact ⟨k,rfl⟩

#print axioms exhaustive
end BatchData
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)
  (y : Named D early.D late.D r b) (order : Equiv.Perm (Fin (Fintype.card a.Away)))

def batchRow (k : Fin (Fintype.card a.Away)) : BidRow PairBid p w q0 :=
  let u := (Assignment.front r b y).1
  BidRow.localRow early late y q0 a.hu a.hw a.old a.sv a.nv a.sz a.nz
    (poolSmaller (root u) (firstOwners r b y) (score u)) a.mv a.mz a.mid a.next
    (offerAt a.u a.g d a.M a.N (root u) (score u))
    (poolSelected a.hu a.hw a.v a.nz a.next a.g a.M d (root u) (firstOwners r b y) (score u))
    (a.labels (order k)) (a.noncenter (order k)) 1 zero_le_one

theorem realized :
    packet r b early late (restored d a.Z a.indexing a.centers q0 root score) y ≤
      PhysicalSum.direct uniformRank a.centers (a.batchRow d q0 root score early late y order) := by
  let u := (Assignment.front r b y).1
  exact localRealization early late y q0
    (fun v => poolAt p w d a.Z (root v) (univ.image v) (score v))
    a.hu a.hw a.old a.sv a.nv a.sz a.nz
    (poolSmaller (root u) (firstOwners r b y) (score u)) a.mv a.mz a.mid a.next
    (offerAt a.u a.g d a.M a.N (root u) (score u))
    (poolSelected a.hu a.hw a.v a.nz a.next a.g a.M d (root u) (firstOwners r b y) (score u))
    uniformRank (fun _ => by unfold uniformRank;positivity) a.centers a.labels order
    a.noncenter a.exhaustive (fun _ => 1) (fun _ => zero_le_one) (fun _ => 1) (by simp)

#print axioms realized
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
