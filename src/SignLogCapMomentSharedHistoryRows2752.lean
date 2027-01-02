import SignLogTargetTape2752
import Uniform2752PhysJob
import SignLogWrite2752

/-! Separation of row-labelled requests from earlier permitted addresses.
See docs/reduction/SharedRowHistorySeparation2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Alias29.U2752.Signer.Scan
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem shared_addr_ne_history {fs : History Place} {p : Place} {s : Fin 3}
    (selected : ¬ Uniform2752.PhysSelect.excluded fs p)
    (stratum : Uniform2752.PhysSelect.stratum fs p = some s.val)
    {k : ℕ} (below : k ≤ s.val) {f : Place × Uniform2754.Calls.Digest.Stage}
    (old : f ∈ fs) (l : ℕ) : addr k p ≠ addr l f.1 := by
  have leaf : p ≠ f.1 := by
    intro same
    apply selected
    refine ⟨f,old,?_⟩
    rw [same]
    cases f.2 <;> rfl
  have branch (pos : 0 < s.val) : ¬ ∃ g ∈ fs, p.2 = g.1.2 := by
    intro found
    have forced : Uniform2752.PhysSelect.stratum fs p = some 0 := by
      unfold Uniform2752.PhysSelect.stratum
      rw [if_pos found]
    have eq : s.val = 0 := Option.some.inj (stratum.symm.trans forced)
    omega
  have suffix (pos : 1 < s.val) : p.2.2 ≠ f.1.2.2 := by
    intro same
    have found : ∃ g ∈ fs, p.2.2 = g.1.2.2 := ⟨f,old,same⟩
    have forced : Uniform2752.PhysSelect.stratum fs p = some 1 := by
      unfold Uniform2752.PhysSelect.stratum
      rw [if_neg (branch (by omega)),if_pos found]
    have eq : s.val = 1 := Option.some.inj (stratum.symm.trans forced)
    omega
  have small : k < 3 := below.trans_lt s.isLt
  interval_cases k
  · intro same
    rcases l with _ | _ | _ | l <;> simp [addr] at same
    exact leaf same
  · intro same
    rcases l with _ | _ | _ | l <;> simp [addr] at same
    exact branch (by omega) ⟨f,old,same⟩
  · intro same
    rcases l with _ | _ | _ | l <;> simp [addr] at same
    exact suffix (by omega) same

theorem addr_ne_higher {p : Place} {k l : ℕ} (small : k < 3) (above : k < l) :
    addr k p ≠ addr l p := by
  interval_cases k <;>
    rcases l with _ | _ | _ | l <;>
    first | omega | simp [addr]

/-- The historical footprint needed to exclude row-specific queries from the stage's input. -/
def SharedRowHistory (fs : History Place) (p : Place) (k : ℕ) (past : List Query) : Prop :=
  ∀ q ∈ past, unpackWord q.2 0 = 3 ∨ common q ∨
    (∃ f ∈ fs, ∃ l, permitted (addr l f.1) q) ∨
    ∃ l, k < l ∧ permitted (addr l p) q

theorem row_not_in_shared_history {fs : History Place} {p : Place} {s : Fin 3} {k : ℕ}
    {past : List Query} {q : Query} {mark : Mark} {answer : BitVec 256}
    (selected : selectPhys mark fs answer = some p)
    (stratum : Uniform2752.PhysSelect.stratum fs p = some s.val) (below : k ≤ s.val)
    (history : SharedRowHistory fs p k past) (permittedNow : permitted (addr k p) q)
    (row : row2752 q = some (addr k p)) : q ∉ past := by
  intro seen
  rcases history q seen with message | generic | ⟨f,old,l,prior⟩ | ⟨l,above,prior⟩
  · exact permittedNow.1 message
  · have unlabelled := generic.2
    rw [row] at unlabelled
    cases unlabelled
  · exact shared_addr_ne_history (selectPhys_some selected).2 stratum below old l (prior.2 _ row)
  · exact addr_ne_higher (below.trans_lt s.isLt) above (prior.2 _ row)


/-- Every reached row from the recorded failure up to the root. -/
def failureRow : Stage → ℕ
  | .owner => 0
  | .first => 1
  | .second => 2
  | .third => 3

def RecordedPermission (fs : History Place) (q : Query) : Prop :=
  ∃ f ∈ fs, ∃ l, failureRow f.2 ≤ l ∧ permitted (addr l f.1) q

/-- A recorded failure address is determined by the bitmap/log data.
The original place of that failure may vary between two interpretations. -/
theorem failure_address_in_common_memory {fs gs : History Place} {t : MachineState}
    (source : Both fs t) (target : Both gs t) {f : Place × Stage} (mem : f ∈ fs) :
    ∃ g ∈ gs, g.2 = f.2 ∧ addrEq f.2 f.1 g.1 := by
  have key (k : ℕ) (h : k ∈ Keys.keys fs) : k ∈ Keys.keys gs := by
    have small := Keys.key_lt fs k h
    exact (Keys.found gs t target.log k small).mp ((Keys.found fs t source.log k small).mpr h)
  rcases f with ⟨p,f⟩
  cases f with
  | owner =>
    have leaf : Keys.leaf p ∈ Keys.keys fs :=
      (Keys.leaf_mem fs p).mpr ⟨(p,.owner),mem,rfl,rfl⟩
    exact (Keys.leaf_mem gs p).mp (key _ leaf)
  | first =>
    have branch : Keys.branch p ∈ Keys.keys fs :=
      (Keys.branch_mem fs p).mpr ⟨(p,.first),mem,rfl,rfl⟩
    exact (Keys.branch_mem gs p).mp (key _ branch)
  | second =>
    have found : Bitmap.second fs p := ⟨(p,.second),mem,rfl,rfl⟩
    exact ((Bitmap.encoding.mp target.bitmap p).2).mp
      (((Bitmap.encoding.mp source.bitmap p).2).mpr found)
  | third =>
    have found : Bitmap.third fs p := ⟨(p,.third),mem,rfl,rfl⟩
    have firstByte := (Bitmap.encoding.mp source.bitmap p).1
    have secondByte := (Bitmap.encoding.mp target.bitmap p).1
    rw [if_pos found] at firstByte
    by_cases also : Bitmap.third gs p
    · exact also
    · rw [if_neg also,firstByte] at secondByte
      exact False.elim ((by decide : (1 : BitVec 8) ≠ 0) secondByte)

theorem visited_addr_eq {p q : Place} {f : Stage} {l : ℕ}
    (same : addrEq f p q) (visited : failureRow f ≤ l) : addr l p = addr l q := by
  cases f <;> rcases l with _ | _ | _ | l <;>
    simp only [addrEq,failureRow,addr] at same visited ⊢ <;>
    first | omega | simp [same]

theorem recorded_permission_common_memory {fs gs : History Place} {t : MachineState}
    (source : Both fs t) (target : Both gs t) {q : Query} :
    RecordedPermission fs q → RecordedPermission gs q := by
  rintro ⟨f,mem,l,visited,okay⟩
  obtain ⟨g,old,stage,same⟩ := failure_address_in_common_memory source target mem
  refine ⟨g,old,l,by rw [stage]; exact visited,?_⟩
  rw [← visited_addr_eq same visited]
  exact okay

#print axioms shared_addr_ne_history
#print axioms addr_ne_higher
#print axioms row_not_in_shared_history
#print axioms failure_address_in_common_memory
#print axioms recorded_permission_common_memory

end
end Alias29.U2752.SignerLog.Scan.TargetStages
