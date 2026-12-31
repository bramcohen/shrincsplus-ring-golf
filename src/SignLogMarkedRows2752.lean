import SignLogKeyTail2752
import SignLogTargetRate2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Reuse.Mask (FirstPass)
open Uniform2752.GiveUp.DirectRows (eligible)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

open LogRows (header PricedInput)
variable (sk : SecretKey) (m : Message) (mark : Digest.Mark)

def MarkedSearch (D : Finset Query) (one : ∀ q : Query, q.1 = 0 → q ∈ D) : Prop :=
  ∀ (n k : ℕ) (fs : Loop.History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys (tailEntry sk m) mark (visit sk m) (fun x => evalWithAnswerFn (extend D ∅ x.1) (markedLost sk mark) = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      PricedInput (header (p := p) (i := i) (fun _ => one _ rfl)) (tailEntry sk m) n
        (Refresh.paint (lockedRun (tailEntry sk m) (LogRows.C (tailEntry sk m) D)
          (footPhys (LogRows.C (tailEntry sk m) D) (LogRows.R D)) fs) x.1 w)
        (Function.update x.2 (Refresh.pos (2^25) n) a)
        (LogRows.failed (tailEntry sk m) (S sk m) n x a p i)

def markedActive {D : Finset Query} {one : ∀ q : Query, q.1 = 0 → q ∈ D}
    (search : MarkedSearch sk m mark D one) : ActiveRows sk m mark D :=
  fun n k fs x ready a p sel i active w =>
    (search n k fs x ready a p sel i active w).pass _ _ _ _ _ _

theorem markedRows
    (search : ∀ D, Covers D → ∀ one, MarkedSearch sk m mark D one) :
    HasRows sk m mark := by
  intro D
  suffices ∀ N : ℕ, 2^64 ≤ N → ∃ E : Finset Query, D ⊆ E ∧ Covers E ∧
      Nonempty (ActiveRows sk m mark E) from this _ le_rfl
  intro N hN
  let E := D ∪ tableBound N
  have bound : tableBound N ⊆ E := Finset.subset_union_right
  have ok := rateDomain_covers hN bound
  exact ⟨E,Finset.subset_union_left,ok,
    ⟨markedActive sk m mark (search E ok (rateDomain_one hN bound))⟩⟩

end
end Alias29.U2752.SignerLog.Scan.TargetStages
