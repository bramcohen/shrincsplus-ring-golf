import SignLogTargetTape2752
import Uniform2752PhysJob

/-! Separation of row-labelled requests from earlier permitted addresses.
See docs/reduction/SharedRowHistorySeparation2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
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

#print axioms shared_addr_ne_history
#print axioms addr_ne_higher
#print axioms row_not_in_shared_history

end
end Alias29.U2752.SignerLog.Scan.TargetStages
