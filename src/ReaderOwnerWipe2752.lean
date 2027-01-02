import ReaderOwnerReady2752

/-! A synthetic clear state with zero owner labels. See ReaderOwnerClear2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High)
open Attached.Route (height OwnerInputs)
open RingRows.LogCharge (AtClear)
open Retry.A5 (emptyChoices)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {d : ℕ}

def wipe (s : MachineState) : MachineState :=
  { s with mem := fun p =>
    if 0x44000 ≤ p.toNat ∧ p.toNat < 0x48000 then 0 else s.getMem p }

theorem wipeZero (s : MachineState) (p : Word) (lo : 0x44000 ≤ p.toNat)
    (hi : p.toNat < 0x48000) : (wipe s).getMem p = 0 := by
  change (if 0x44000 ≤ p.toNat ∧ p.toNat < 0x48000 then 0 else s.getMem p) = 0
  rw [if_pos ⟨lo,hi⟩]

theorem wipeKeep (s : MachineState) (p : Word) (away : p.toNat < 0x44000 ∨ 0x48000 ≤ p.toNat) :
    (wipe s).getMem p = s.getMem p := by
  change (if 0x44000 ≤ p.toNat ∧ p.toNat < 0x48000 then 0 else s.getMem p) = _
  rw [if_neg (by omega)]

theorem wipeInputs (s : MachineState) : OwnerInputs s (wipe s) := by
  intro p hp
  exact wipeKeep s p (by omega)

theorem wipeOutput (out : Row2.Output s t d) (hi : d ≤ 6) :
    Row2.Output ((wipe s).setReg .x19 0x44000) (wipe t) d := by
  refine ⟨out.pc,out.state,out.owners,?_,?_,?_,?_⟩
  · intro k lane
    change (wipe t).getMem (0x70018+k) = (wipe s).getMem (8192+k)
    have := lane.bounds.1
    rw [wipeKeep,wipeKeep,out.field k lane]
    all_goals
      rw [BitVec.toNat_add]
      have l : (8192 : Word).toNat = 8192 := rfl
      have r : (0x70018 : Word).toNat = 0x70018 := rfl
      omega
  · intro i lt k lane
    change (wipe t).getMem (Row2.dst .siblings i+k) = (wipe s).getMem (Row2.src 8288 i+k)
    have := lane.bounds.1
    rw [wipeKeep,wipeKeep,out.sibling i lt k lane]
    all_goals simp only [Row2.dst,Row2.src,Row2.word,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · intro i lt k lane
    have cap : (2:ℕ)^d ≤ 64 := Nat.pow_le_pow_right (by decide) hi
    have := lane.bounds.1
    have span : 0x44000 ≤ (Row2.dst .labels i+k).toNat ∧
        (Row2.dst .labels i+k).toNat < 0x48000 := by
      rw [Row2.dst,Row2.word,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    change (wipe t).getMem (Row2.dst .labels i+k) = (wipe s).getMem (Row2.dst .labels i+k)
    rw [wipeZero _ _ span.1 span.2,wipeZero _ _ span.1 span.2]
  · intro p outside
    change (if 0x44000 ≤ p.toNat ∧ p.toNat < 0x48000 then 0 else t.getMem p) =
      (if 0x44000 ≤ p.toNat ∧ p.toNat < 0x48000 then 0 else s.getMem p)
    rw [out.other p outside]

theorem wipeClear (clear : AtClear d s t) (hi : d ≤ 6) : AtClear d s (wipe t) := by
  refine ⟨⟨clear.pc,clear.state,?_,clear.owners,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [wipeKeep _ _ (by decide)]
    exact clear.height
  · intro p retry
    rw [wipeKeep,clear.retry p retry]
    rcases retry with ls|large
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ls
      rcases ls with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · omega
  · intro p bitmap
    unfold Bitmap.Region at bitmap
    rw [wipeKeep _ p (by omega)]
    exact clear.history p bitmap
  · intro p lo bound
    rw [wipeKeep _ p (by omega),clear.saved p lo bound]
  · obtain ⟨u,out⟩ := clear.copies
    exact ⟨_,wipeOutput out hi⟩
  · intro p lo bound
    rw [wipeKeep _ p (by omega),clear.fields p lo bound]
  · intro i lt
    rw [wipeKeep,clear.records i lt]
    rw [Stores.RingMeta.slot,BitVec.toNat_ofNat]
    omega
  · intro p store
    rw [wipeKeep,clear.storage p store]
    unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage at store
    omega

#print axioms wipeZero
#print axioms wipeKeep
#print axioms wipeInputs
#print axioms wipeOutput
#print axioms wipeClear
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
