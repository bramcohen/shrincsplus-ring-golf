import SignLogCapChildSharedWord2752
import SignLogCapOwnerMachine2752
import SignLogRowCarry2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)
open Alias29.U2752.MaskClasses (row2752 kindRow offerAddr2752)
open Alias29.U2752.OfferClass (offerOf offerWords)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (R outside place extend_out)
open Alias29.U2752.SignerLog.Scan.TargetStages (ownerHash)
open Uniform2752.Asked (projected)
open Alias29.Shortage (Ans)
open scoped Classical

theorem noRow {q : Query} (e : Early q) : row2752 q = none := by
  obtain ⟨one,tag,lo,_⟩ := e
  have off : frame q = none := by
    cases eq : frame q with
    | none => rfl
    | some key =>
      obtain ⟨r,m⟩ := key
      have same := frame_eq.mp eq
      subst q
      unfold msg at tag
      rw [query_word 1 (by decide) _ (by decide)] at tag
      change 3 % 256 = 231 at tag
      omega
  have kind : classifyQuery q = .other := by
    unfold classifyQuery
    rw [off,if_neg (by simp),if_neg (by simp [one])]
    unfold classifyWords
    dsimp only
    rw [if_pos tag]
    split_ifs <;> first | rfl | omega
  have judge : offerAddr2752 q = none := by
    unfold offerAddr2752 offerOf
    rw [off,if_neg (by simp),if_neg (by simp [one])]
    simp [offerWords,tag]
  rw [row2752,kind,kindRow,judge]
  rfl

theorem installed {D : Finset Query} (p : Place) (u : D → Ans) (v : R D 0 p → Ans) :
    Same (ownerHash p (Alias29.Contest.extend D ∅ u))
      (ownerHash p (Alias29.Contest.extend D ∅ ((place (R D 0 p)).install u v))) := by
  intro q e
  have away : outside D 0 p q := by
    intro z eq
    have row := z.property.2.1
    rw [eq,noRow e] at row
    cases row
  unfold ownerHash projected
  split
  · exact extend_out (i := 0) u v away
  · rfl

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
