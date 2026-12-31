import SignLogHeapHeadFrame2752
import SignLogHeapSchedule2752
import SignRouteOfferFrame
import VerificationFixedHash

/-! Shared search frames. See SignLogStepFrame2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached.Route.LowerCall (Safe Preserved)
set_option autoImplicit false

def queryBlocks (qs : List Query) : ℕ := (qs.map (fun q => q.blocks)).sum

def SearchMemory (s t : MachineState) : Prop :=
  ∀ x : Word, x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
    0x800000 ≤ x.toNat → t.getMem x = s.getMem x

def StepFrame (h : Hash) (s t : MachineState) (qs : List Query) (d : ℕ) : Prop :=
  HeadFrame s t ∧ Preserved s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧
    (∀ x : Word, 0x800000 ≤ x.toNat → x.toNat < 0xff6000 → t.getMem x = s.getMem x) ∧
    FixedSegment SignerLog.image h (Eq t) s (queryBlocks qs) d

variable {h : Hash} {s t u : MachineState} {qs rs : List Query} {d e k : ℕ}

theorem queryBlocks_append (xs ys : List Query) :
    queryBlocks (xs ++ ys) = queryBlocks xs + queryBlocks ys := by
  simp [queryBlocks]

theorem StepFrame.refl (h : Hash) (s : MachineState) : StepFrame h s s [] 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, .next rfl⟩

theorem StepFrame.weaken (p : StepFrame h s t qs d) (le : d ≤ e) : StepFrame h s t qs e :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.weaken le_rfl le⟩

theorem StepFrame.trans (p : StepFrame h s t qs d) (r : StepFrame h t u rs e) :
    StepFrame h s u (qs ++ rs) (d + e) := by
  refine ⟨p.1.trans r.1,p.2.1.trans r.2.1,r.2.2.1.trans p.2.2.1,
    fun x lo hi => (r.2.2.2.1 x lo hi).trans (p.2.2.2.1 x lo hi),?_⟩
  rw [queryBlocks_append]
  exact p.2.2.2.2.bind fun _ eq => eq ▸ r.2.2.2.2

def SearchKeep (s t : MachineState) : Prop := HeadFrame s t ∧ SearchMemory s t

theorem SearchKeep.of_mem (m : t.mem = s.mem) : SearchKeep s t :=
  ⟨.of_mem m,fun _ _ => by simp only [MachineState.getMem,m]⟩

theorem SearchKeep.trans (a : SearchKeep s t) (b : SearchKeep t u) : SearchKeep s u :=
  ⟨a.1.trans b.1,fun x hx => (b.2 x hx).trans (a.2 x hx)⟩

#print axioms SearchKeep.of_mem
#print axioms SearchKeep.trans

theorem StepFrame.of_run (head : HeadFrame s t) (keep : SearchMemory s t)
    (run : FixedSegment SignerLog.image h (Eq t) s (queryBlocks qs) d) :
    StepFrame h s t qs d := by
  refine ⟨head,?_,keep _ (.inl (by decide)),fun x lo _ => keep x (.inr (.inr lo)),run⟩
  intro x ok
  apply keep
  unfold Safe at ok
  omega

theorem StepFrame.ordinary (h : Hash) (run : Steps SignerLog.image s k d t)
    (head : HeadFrame s t) (keep : SearchMemory s t) : StepFrame h s t [] d := by
  refine of_run head keep ?_
  change FixedSegment SignerLog.image h (Eq t) s 0 d
  simpa only [Nat.add_zero] using
    (FixedSegment.steps run (FixedSegment.next (h := h) (post := Eq t) rfl))

theorem StepFrame.noStores (h : Hash) (run : Steps SignerLog.image s k d t)
    (mem : t.mem = s.mem) : StepFrame h s t [] d :=
  .ordinary h run (.of_mem mem) (fun _ _ => by simp only [MachineState.getMem,mem])

theorem searchMemory_one {p : Word} (lo : 0x80000 ≤ p.toNat) (hi : p.toNat < 0x800000)
    (keep : ∀ x, x ≠ p → t.getMem x = s.getMem x) : SearchMemory s t := by
  intro x ok
  apply keep
  rintro rfl
  omega

theorem SearchMemory.trans (p : SearchMemory s t) (r : SearchMemory t u) :
    SearchMemory s u := fun x hx => (r x hx).trans (p x hx)

open LowerFrames (count)
open Signer.Scan.Attached (Layer)

theorem lists_total (l : Layer) :
    (lists l (count l)).toNat = 0xc0000 + 72 * Schedule.total l := by
  have acc (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ count l) :
      (lists l j).toNat = 0xc0000 + 72 * ∑ i ∈ Finset.Ico 2 j, capacity l i := by
    induction j, lo using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self,Finset.sum_empty]
      cases l <;> decide
    | succ j lo ih =>
      rw [list_step hi,ih (by omega),Finset.sum_Ico_succ_top lo]
      omega
  rw [acc _ (by cases l <;> decide) le_rfl,Schedule.cap_sum]

theorem list_bank {l : Layer} {j : ℕ} (hj : j ≤ count l) :
    (lists l j).toNat ≤ 0x800000 := by
  have mono (i : ℕ) (lo : j ≤ i) (hi : i ≤ count l) :
      (lists l j).toNat ≤ (lists l i).toNat := by
    induction i, lo using Nat.le_induction with
    | base => exact le_rfl
    | succ i lo ih =>
      rw [list_step hi]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
  refine (mono _ hj le_rfl).trans ?_
  rw [lists_total]
  cases l <;> decide

#print axioms StepFrame.of_run
#print axioms SearchMemory.trans
#print axioms lists_total
#print axioms list_bank
#print axioms searchMemory_one
#print axioms queryBlocks_append
#print axioms StepFrame.refl
#print axioms StepFrame.weaken
#print axioms StepFrame.trans
#print axioms StepFrame.ordinary
#print axioms StepFrame.noStores
end Alias29.U2752.LogHeap.Logical.Traverse
