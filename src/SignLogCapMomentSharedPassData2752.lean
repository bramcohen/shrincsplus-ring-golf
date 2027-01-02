import SignLogCapMomentSharedHistoryRows2752
import SignLogCapMomentPaidA5LowerTrace2752

/-! Normalized pass facts are identified by the visited ancestor address.
See docs/reduction/SharedPrefixInheritedPasses2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2752.PhysSelect (addrEq excluded stratum)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def normalizedHT1Target (h : Hash) (v : MachineState) (p : Place) : ℕ :=
  readTarget (evalWithAnswerFn h (run v .ht2 0 (chosenAt p .ht2))).1

def normalizedRowTarget (h : Hash) (v : MachineState) (p : Place) : Layer → ℕ
  | .ht2 => 0
  | .ht1 => normalizedHT1Target h v p
  | .ht0 => readTarget (evalWithAnswerFn h (run v .ht1 (normalizedHT1Target h v p) (chosenAt p .ht1))).1

def NormalizedPass (h : Hash) (v : MachineState) (p : Place) (l : Layer) : Prop :=
  (evalWithAnswerFn h (run v l (normalizedRowTarget h v p l) (baseAt p l))).1.pc = successPC l

def PassedRange (h : Hash) (v : MachineState) (p : Place) (lo hi : ℕ) : Prop :=
  ∀ l, lo < judgeIndex l → judgeIndex l ≤ hi → NormalizedPass h v p l

def PassedHistory (h : Hash) (v : MachineState) (fs : History Place) : Prop :=
  ∀ f ∈ fs, PassedRange h v f.1 (failureRow f.2) 3

private theorem normalized_pass_top {h : Hash} {v : MachineState} {p q : Place}
    (same : p.2.2.2 = q.2.2.2) : NormalizedPass h v p .ht2 ↔ NormalizedPass h v q .ht2 := by
  simp only [NormalizedPass,normalizedRowTarget,baseAt,same]

private theorem normalized_pass_suffix {h : Hash} {v : MachineState} {p q : Place}
    (same : p.2.2 = q.2.2) : NormalizedPass h v p .ht1 ↔ NormalizedPass h v q .ht1 := by
  have top := congrArg Prod.snd same
  simp only [NormalizedPass,normalizedRowTarget,normalizedHT1Target,baseAt,chosenAt,same,top]

private theorem normalized_pass_branch {h : Hash} {v : MachineState} {p q : Place}
    (same : p.2 = q.2) : NormalizedPass h v p .ht0 ↔ NormalizedPass h v q .ht0 := by
  have suffix := congrArg Prod.snd same
  simp only [NormalizedPass,normalizedRowTarget,normalizedHT1Target,baseAt,chosenAt,same,suffix]

theorem normalized_pass_of_address {h : Hash} {v : MachineState} {p q : Place} {f : Stage}
    {l : Layer} (same : addrEq f p q) (above : failureRow f ≤ judgeIndex l) :
    NormalizedPass h v p l ↔ NormalizedPass h v q l := by
  cases f with
  | owner =>
    change p = q at same
    rw [same]
  | first =>
    change p.2 = q.2 at same
    have suffix := congrArg Prod.snd same
    cases l with
    | ht2 => exact normalized_pass_top (congrArg Prod.snd suffix)
    | ht1 => exact normalized_pass_suffix suffix
    | ht0 => exact normalized_pass_branch same
  | second =>
    change p.2.2 = q.2.2 at same
    cases l with
    | ht2 => exact normalized_pass_top (congrArg Prod.snd same)
    | ht1 => exact normalized_pass_suffix same
    | ht0 => have bad : 2 ≤ 1 := above; omega
  | third =>
    change p.2.2.2 = q.2.2.2 at same
    cases l with
    | ht2 => exact normalized_pass_top same
    | ht1 => have bad : 3 ≤ 2 := above; omega
    | ht0 => have bad : 3 ≤ 1 := above; omega

theorem PassedRange.prepend {h : Hash} {v : MachineState} {p : Place} {lo : ℕ} {l : Layer}
    (head : NormalizedPass h v p l) (tail : PassedRange h v p lo (judgeIndex l - 1)) :
    PassedRange h v p lo (judgeIndex l) := by
  intro k low high
  by_cases same : judgeIndex k = judgeIndex l
  · have layer : k = l := by cases k <;> cases l <;> simp_all [judgeIndex]
    rw [layer]
    exact head
  · exact tail k low (by omega)

theorem PassedHistory.transfer {h : Hash} {v t : MachineState} {fs gs : History Place}
    (source : Both fs t) (target : Both gs t) (known : PassedHistory h v fs) : PassedHistory h v gs := by
  intro f mem l low high
  obtain ⟨g,old,stage,same⟩ := failure_address_in_common_memory target source mem
  have oldLow : failureRow g.2 < judgeIndex l := by rw [stage]; exact low
  exact (normalized_pass_of_address same low.le).mpr (known g old l oldLow high)

private theorem selected_record_has_earlier_failure {fs : History Place} {p : Place}
    {f : Place × Stage} {r : Stage} (selected : ¬ excluded fs p) (mem : f ∈ fs)
    (same : addrEq r p f.1) : failureRow f.2 < failureRow r := by
  by_contra bad
  have addresses := visited_addr_eq same (Nat.le_of_not_gt bad)
  have excludedHere : addrEq f.2 p f.1 := by
    cases f.2 <;> simpa only [addrEq,failureRow,addr,Uniform2752.Reuse.Mask.Addr.leaf.injEq,
      Uniform2752.Reuse.Mask.Addr.branch.injEq,Uniform2752.Reuse.Mask.Addr.suffix.injEq,
      Uniform2752.Reuse.Mask.Addr.top.injEq] using addresses
  exact selected ⟨f,mem,excludedHere⟩

theorem inherited_shared_passes {h : Hash} {v : MachineState} {fs : History Place} {p : Place}
    {s : Fin 3} (history : PassedHistory h v fs) (selected : ¬ excluded fs p)
    (atStratum : stratum fs p = some s.val) : PassedRange h v p s.val 3 := by
  have carry {f : Place × Stage} {r : Stage} (mem : f ∈ fs)
      (same : addrEq r p f.1) (number : failureRow r = s.val+1) : PassedRange h v p s.val 3 := by
    have earlier := selected_record_has_earlier_failure selected mem same
    intro l low high
    exact (normalized_pass_of_address same (by omega)).mpr (history f mem l (by omega) high)
  unfold stratum at atStratum
  split at atStratum
  next branch =>
    obtain ⟨f,mem,same⟩ := branch
    have level := Option.some.inj atStratum
    exact carry (r := .first) mem same (by change 1 = s.val+1; omega)
  next =>
    split at atStratum
    next suffix =>
      obtain ⟨f,mem,same⟩ := suffix
      have level := Option.some.inj atStratum
      exact carry (r := .second) mem same (by change 2 = s.val+1; omega)
    next =>
      split at atStratum
      next top =>
        obtain ⟨f,mem,same⟩ := top
        have level := Option.some.inj atStratum
        exact carry (r := .third) mem same (by change 3 = s.val+1; omega)
      next => cases atStratum

#print axioms normalized_pass_of_address
#print axioms PassedHistory.transfer
#print axioms inherited_shared_passes

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
