import SignLogCapMomentFreshObserved2752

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

def SeedSeen (i : ℕ) (g : D → BitVec 256) : Prop :=
  let r := SaltWire.seed (zM sk m)
  r ∉ D ∨ r ∈ readAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) ∨
    r ∈ keyRead top ((m, g) : Sample D)

variable {sk top m tree0 mark0}

theorem view_iff_kap {j : Level} (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (seed : SeedSeen sk top m tree0 mark0 i g) :
    view sk top m tree0 mark0 i g' = view sk top m tree0 mark0 i g ↔
      kap sk top m tree0 mark0 i g' = kap sk top m tree0 mark0 i g := by
  refine ⟨fun e => ?_,view_of_kap⟩
  have eo := observed_live hl e
  have ek := keyView_const sub sk (keyedView tree0 top) (keyedView mark0 top) top
    (i := i) (x := ((m,g) : Sample D)) (y := ((m,g') : Sample D)) e.symm
  have es : @Eq (BitVec 256) (hashOf ((m,g) : Sample D) (SaltWire.seed (zM sk m)))
      (hashOf ((m,g') : Sample D) (SaltWire.seed (zM sk m))) := by
    rcases seed with off | seen
    · rw [hashOf_out off,hashOf_out off]
    · exact (view_agree e _ seen).symm
  have cs := cutsG_agree sk top m tree0 mark0 (i := i) le_rfl eo ek es
  have eT : cutT sk top m tree0 mark0 i g' = cutT sk top m tree0 mark0 i g := by
    have c := cs i le_rfl
    unfold cutsG at c
    unfold cutT Cuts.timeL
    rw [c]
  unfold kap
  refine Prod.ext (Fin.ext eT) (Prod.ext ?_ (Prod.ext ek.symm es.symm))
  show obsAt sub sk m (cutT sk top m tree0 mark0 i g') g' =
    obsAt sub sk m (cutT sk top m tree0 mark0 i g) g
  rw [eT]
  exact eo.symm

#print axioms view_iff_kap

end FreshCut
end
end Alias29.U2752.LogCap.Price
