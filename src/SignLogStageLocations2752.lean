import SignLogTargetReplay2752
import SignLogLocations2752

/-! See docs/reduction/SignLogStageLocations2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (AddressStages Within)
open Uniform2752.KeyTreeSep (KeyWord)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {D : Finset Query} (sk : SecretKey) (m : Message) (s : MachineState)

theorem logFlags : DirectReplay.Flags (visit sk m) (S sk m) :=
  ⟨compose sk m, ok3 sk m, ok2 sk m, ok1 sk m, carry3 sk m, carry2 sk m⟩

theorem promote (k : ℕ) (p : Place) :
    liftD (C s D ∪ R D k p) ⊆ liftD (LogRows.C s D ∪ LogRows.R D k p) := by
  apply liftD_mono
  intro d e
  by_cases key : KeyWord d.val
  · exact Or.inl (Or.inl key)
  rcases e with c | r
  · exact Or.inl (Or.inr c)
  have eq : addr k p = LogRows.addr k p := by
    rcases k with _ | _ | _ | k <;> rfl
  exact Or.inr ⟨r.1, r.2.trans (congrArg some eq), key⟩

theorem calls_of_within {X : Type} {A : Set Query} {h : Hash} {x : OracleComp HashSpec X}
    (e : Within A h x) : ∀ q ∈ Asked.calls h x, q ∈ A := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    change ∀ q ∈ ([] : List Query), q ∈ A
    simp
  | query_bind q k ih =>
    change q ∈ A ∧ Within A h (k (h q)) at e
    change ∀ y ∈ q :: Asked.calls h (k (h q)), y ∈ A
    intro y hy
    rcases List.mem_cons.mp hy with rfl | tail
    · exact e.1
    exact ih (h q) e.2 y tail

variable (cover : Covers D)
include cover

theorem logLocations : LogRows.Locations s D (S sk m) where
  third x sa a p q h :=
    promote s 3 p (calls_of_within (AddressStages.select_within p.2.2.1
      (top (h := RetryPrefix.table s x) sk m s cover p)) q h)
  second x sa a p o q h := by
    have e := promote s 2 p (calls_of_within (AddressStages.select_within p.2.1
      (middle (h := RetryPrefix.table s x) sk m s cover p o)) q h)
    refine liftD_mono ?_ e
    rintro d (c|r)
    · exact Or.inl (Or.inl c)
    · exact Or.inr r
  first x sa a p o q h := by
    have e := promote s 1 p (calls_of_within (AddressStages.select_within p.1
      (bottom (h := RetryPrefix.table s x) sk m s cover p o)) q h)
    refine liftD_mono ?_ e
    rintro d (c|r)
    · exact Or.inl (Or.inl (Or.inl c))
    · exact Or.inr r

theorem owner_log_calls (h : Hash) (r : Salt) (a : BitVec 256) (p : Place) (o : ℕ) :
    ∀ q ∈ Asked.calls h ((S sk m r a).s0 p o),
      q ∈ liftD (LogRows.C s D ∪ LogRows.R D 0 p) :=
  fun q e => promote s 0 p (calls_of_within (last (h := h) sk m s cover p r a o) q e)

theorem logReplay :
    ReplayFacts s (visit sk m) (S sk m) (LogRows.C s D) (LogRows.R D) :=
  (logLocations sk m s cover).replay (logFlags sk m)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
