import SignLogCapMomentUnread2752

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

abbrev view (i : ℕ) (g : D → BitVec 256) :=
  transcript sub sk (keyedView tree0 top) (keyedView mark0 top) top i ((m, g) : Sample D)

theorem view_split (i : ℕ) (g : D → BitVec 256) :
    view sk top m tree0 mark0 i g =
      fun d => match obsAt sub sk m
        (cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D)) g d with
        | some w => some w
        | none => keyView top ((m, g) : Sample D) d := by
  funext d
  unfold view transcript readAt obsAt keyView keyRead
  split_ifs <;> first | rfl | tauto

variable {sk top m tree0 mark0}

theorem view_of_kap (e : kap sk top m tree0 mark0 i g' = kap sk top m tree0 mark0 i g) :
    view sk top m tree0 mark0 i g' = view sk top m tree0 mark0 i g := by
  have obs := obsAt_mono sub sk m (cutTime_le_cutT (sk := sk) (m := m) (i := i) (g := g')
    (top := top) (tree0 := tree0) (mark0 := mark0)) (kap_obs e)
  rw [view_split,view_split,obs,cutTime_class e,kap_key e]

theorem view_agree (e : view sk top m tree0 mark0 i g' = view sk top m tree0 mark0 i g)
    (r : Query) (used : r ∈ readAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) ∨
      r ∈ keyRead top ((m, g) : Sample D)) :
    hashOf ((m, g') : Sample D) r = hashOf ((m, g) : Sample D) r := by
  by_cases h : r ∈ D
  · let d : D := ⟨r,h⟩
    have eq := congrFun e d
    unfold view transcript at eq
    rw [if_pos (show (d : Query) ∈ readAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) ∨
        (d : Query) ∈ keyRead top ((m, g) : Sample D) from used)] at eq
    change hashOf ((m, g') : Sample D) d = hashOf ((m, g) : Sample D) d
    rw [hashOf_mem (x := ((m, g') : Sample D)) d, hashOf_mem (x := ((m, g) : Sample D)) d]
    split at eq
    · exact Option.some.inj eq
    · contradiction
  · rw [hashOf_out h,hashOf_out h]

#print axioms view_split
#print axioms view_of_kap
#print axioms view_agree

end FreshCut
end
end Alias29.U2752.LogCap.Price
