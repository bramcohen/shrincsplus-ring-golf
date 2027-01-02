import SignLogCapMomentFreshView2752

/-! FreshCutClasses2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}

variable {sk top m tree0 mark0}

theorem time_live {j : Level} (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) =
      cutT sk top m tree0 mark0 i g := by
  have st := Cuts.segment_status (L := CYCLE_LIMIT)
    (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top))
    (runOpen sub sk) (runState sub sk) ((m,g) : Sample D) i j hl
  obtain ⟨n,e,_,_⟩ := Cuts.status_some st
  unfold cutTime Cuts.time cutT Cuts.timeL
  rw [e] <;> rfl

theorem observed_live {j : Level} (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (e : view sk top m tree0 mark0 i g' = view sk top m tree0 mark0 i g) :
    obsAt sub sk m (cutT sk top m tree0 mark0 i g) g =
      obsAt sub sk m (cutT sk top m tree0 mark0 i g) g' := by
  rw [← time_live hl]
  let T := cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D)
  have same (r : Query) (hr : r ∈ callsG sk m g T) :
      hashOf ((m,g') : Sample D) r = hashOf ((m,g) : Sample D) r :=
    view_agree e r (Or.inl hr)
  have ec := calls_on_calls (hashOf ((m,g) : Sample D)) (hashOf ((m,g') : Sample D))
    (Riscv.execute (sub.image .sign) T (entryOf sub sk ((m,g) : Sample D))) same
  have ent : entryOf sub sk ((m,g') : Sample D) = entryOf sub sk ((m,g) : Sample D) := rfl
  change obsAt sub sk m T g = obsAt sub sk m T g'
  funext d
  unfold obsAt
  rw [ent,ec]
  by_cases hd : (d : Query) ∈ Uniform2752.Asked.calls (hashOf ((m,g) : Sample D))
      (Riscv.execute (sub.image .sign) T (entryOf sub sk ((m,g) : Sample D)))
  · have rep := same d hd
    rw [hashOf_mem (x := ((m,g') : Sample D)) d, hashOf_mem (x := ((m,g) : Sample D)) d] at rep
    rw [if_pos hd,if_pos hd]
    exact congrArg some rep.symm
  · rw [if_neg hd,if_neg hd]

#print axioms time_live
#print axioms observed_live

end FreshCut
end
end Alias29.U2752.LogCap.Price
