import SignLogA5LiveLane2752

/-! See SignLogA5OfferReads2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open PathWire (profile owner observed follow)
open OwnerPath (top chosen sibling)
open Reveal.Opening (Row half quarter)
open Attached.Route (height)
variable {K : Fin 4} {r : ℕ} {p : Paid}

def Starts (A c : ℕ → ℕ) (s : MachineState) :=
  Level A c 0 (s.getReg .x17) ∧ Level A c 0 (s.getReg .x18)

theorem countTop (p : Paid) : (height p.p).count = 2^(OwnerPath.top (PathWire.owner (profile p.p))+1) := by
  unfold height PathWire.owner profile Stores.profileNumber
  by_cases a : p.p.2.1.val < 960 <;> by_cases b : p.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

theorem Level.next (a : Level A c i x) (lane : Lane A c L s) (heightEq : h.count = 2^(n+1))
    (lt : i < n) : Level A c (i+1) (Lower.children s x).1 ∧
      Level A c (i+1) (Lower.children s x).2 := by
  obtain ⟨j,lo,hi,z⟩ := a
  have pos : 0 < (2:ℕ)^(i+1) := Nat.pow_pos (by decide)
  have le : (2:ℕ)^(i+1+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at le
  obtain ⟨l,r⟩ := z.pair lane (by omega) (by omega)
  exact ⟨⟨2*j,by rw [pow_succ]; omega,by rw [pow_succ]; omega,l⟩,
    2*j+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega,r⟩

theorem Lane.follow (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) (le : i ≤ OwnerPath.top (PathWire.owner K)) :
    Level A c i (PathWire.follow K r s i).1 ∧ Level A c i (PathWire.follow K r s i).2 := by
  induction i with
  | zero => exact start
  | succ i ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    simp only [PathWire.follow]
    split
    · exact x.next lane size le
    · exact y.next lane size le

theorem Lane.observed (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r i : ℕ) :
    Level A c (OwnerPath.top (PathWire.owner K)-i) (PathWire.observed K r s i).1 ∧
    Level A c (OwnerPath.top (PathWire.owner K)-i) (PathWire.observed K r s i).2 :=
  lane.follow start size r (Nat.sub_le _ _)

theorem Level.valid (a : Level A c i x) (lane : Lane A c L s) (size : h.count = 2^(n+1))
    (le : i ≤ n) : Stores.OwnerOffer.Entry x ∧ Fit s x := by
  obtain ⟨j,lo,hi,z⟩ := a
  have pos : 0 < (2:ℕ)^(i+1) := Nat.pow_pos (by decide)
  have bound : (2:ℕ)^(i+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(z.occupied lane.layout (by omega) (by omega)).entry lane.layout.inv,?_⟩
  obtain ⟨k,lt,rfl⟩ := z
  exact lane.values j (by omega) (by omega) k lt

theorem Lane.links (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) : PathWire.Linked K r s := by
  intro i _
  obtain ⟨x,y⟩ := lane.observed start size r i
  exact ⟨(x.valid lane size (Nat.sub_le _ _)).1,(y.valid lane size (Nat.sub_le _ _)).1⟩

theorem Lane.small (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) :
    PathWire.Siblings K r (PathWire.observed K r s) s := by
  intro i _
  obtain ⟨x,y⟩ := lane.observed start size r (OwnerPath.top (PathWire.owner K)-i)
  unfold PathWire.ownerNode sibling
  split
  · exact (y.valid lane size (Nat.sub_le _ _)).2
  · exact (x.valid lane size (Nat.sub_le _ _)).2

theorem Lane.tip (lane : Lane A c L s) (start : Starts A c s)
    (size : h.count = 2^(OwnerPath.top (PathWire.owner K)+1)) (r : ℕ) :
    ∃ j, h.count ≤ j ∧ j < 2*h.count ∧ At A c j (chosen r 0 (PathWire.observed K r s)) := by
  obtain ⟨l,b⟩ := lane.observed start size r 0
  have endLevel : Level A c (OwnerPath.top (PathWire.owner K)) (chosen r 0 (PathWire.observed K r s)) := by
    unfold chosen
    split
    · exact l
    · exact b
  rw [size]
  exact endLevel

#print axioms countTop
#print axioms Level.next
#print axioms Lane.follow
#print axioms Lane.observed
#print axioms Level.valid
#print axioms Lane.links
#print axioms Lane.small
#print axioms Lane.tip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
