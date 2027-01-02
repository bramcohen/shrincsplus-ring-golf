import Uniform2752NonceIsolatedBank

/-! Install the 46 records before the seek. See NonceIsolatedStart2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Isolated
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Uniform2752.Digest (Place)
open Stores.RingMeta (slot slot_nat item)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

def staged (s : MachineState) (n : ℕ) : MachineState where
  pc := 0x6d8c
  regs r := if r = .x2 then 0x18d0 else if r = .x19 then 0x44000 else
    if r = .x26 then BitVec.ofNat 64 (2^n) else 0
  mem x := if e : ∃ i, i < 46 ∧ slot i = x then item s e.choose else s.getMem x

theorem frame (s : MachineState) (n : ℕ) (x : Word)
    (outside : x.toNat < 5184 ∨ 5552 ≤ x.toNat) :
    (staged s n).getMem x = s.getMem x := by
  have no : ¬ ∃ i, i < 46 ∧ slot i = x := by
    rintro ⟨i,hi,rfl⟩
    rw [slot_nat hi] at outside
    omega
  simp only [staged,MachineState.getMem,dif_neg no]

theorem records (s : MachineState) (n i : ℕ) (hi : i < 46) :
    (staged s n).getMem (slot i) = item s i := by
  have e : ∃ j, j < 46 ∧ slot j = slot i := ⟨i,hi,rfl⟩
  have eq := congrArg BitVec.toNat e.choose_spec.2
  rw [slot_nat e.choose_spec.1,slot_nat hi] at eq
  have same : e.choose = i := by omega
  simp only [staged,MachineState.getMem,dif_pos e,same]

variable (c v : MachineState) (p : Place) (y : ℕ)

theorem clean (n : ℕ) (x : Word)
    (region : (8192 ≤ x.toNat ∧ x.toNat < 10000) ∨
      (0x44000 ≤ x.toNat ∧ x.toNat < 0x48000) ∨
      (0x70018 ≤ x.toNat ∧ x.toNat < 0x70480)) :
    (staged (reset c v p y) n).getMem x = 0 :=
  (frame _ _ _ (by omega)).trans (blank c v p y x region)

theorem copies (n : ℕ) :
    let u := staged (reset c v p y) n
    Row2.Output u u n := by
  intro u
  refine ⟨rfl,rfl,rfl,?_,?_,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  · intro k lane
    refine Eq.trans (b := (0 : Word)) ?_ (Eq.symm ?_)
    all_goals
      apply clean
      rcases lane with rfl|rfl|rfl <;> decide
  · intro i hi k lane
    have := lane.bounds
    have ds := Row2.dst_nat (m := .siblings) (i := i) (by omega) lane
    have ss := Row2.src_nat (show Row2.Input 8288 44 .siblings from ⟨rfl,rfl⟩) hi lane
    change (Row2.dst .siblings i+k).toNat = 0x70060 + 24*i + k.toNat at ds
    exact (clean c v p y n (Row2.dst .siblings i+k) (by omega)).trans
      (clean c v p y n (Row2.src 8288 i+k) (by omega)).symm

theorem clear :
    let s := reset c v p y
    let n := (height p).value.toNat
    RingRows.LogCharge.AtClear n s (staged s n) := by
  intro s n
  refine ⟨⟨rfl,rfl,rfl,rfl,?_,?_,?_,⟨_,copies c v p y n⟩⟩,?_,records s n,?_⟩
  · intro x hx
    apply frame
    rcases hx with small|large
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · omega
  · intro x hx
    apply frame
    unfold Bitmap.Region at hx
    omega
  · intro x lo hi
    exact frame _ _ _ (by omega)
  · intro x lo hi
    exact frame _ _ _ (.inl hi)
  · intro x hx
    apply frame
    unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage at hx
    omega

#print axioms frame
#print axioms records
#print axioms clean
#print axioms copies
#print axioms clear
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Isolated
