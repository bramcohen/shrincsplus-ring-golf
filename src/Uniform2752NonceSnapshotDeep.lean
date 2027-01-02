import Uniform2752NonceRecipe
import Uniform2752MaskOwnerWitness

/-! Deep and framed reads survive deletion of a leaf. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {V Ω C : Type} {D : Finset Query} {N : ℕ}
    (B : Draw Ω Empty V N D)
    (baseOf : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (secret : C → SecretKey) (tr : Ω × Half × Half → Trial Empty)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_msg)
open _root_.Alias29.U2752.MaskClasses (row2752 kindRow offerAddr2752)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.OfferClass (offerOf)
open Uniform2752.Reuse.Mask (deepPlace deep_row_none)

theorem framedAway (p : P) (q : Query) (yes : (frame q).isSome) : Away p q := by
  have row : row2752 q = none := by
    have no : offerAddr2752 q = none := by
      unfold offerAddr2752 offerOf
      rw [if_pos yes]
      rfl
    unfold row2752 kindRow classifyQuery
    rw [if_pos yes,no]
    rfl
  unfold Away
  rw [row]
  simp

theorem wordRow (q : Query) :
    (unpackWord q.2 1).toNat / 2^26 % 64 = q.2.toNat / 2^90 % 64 := by
  have eq : (unpackWord q.2 1).toNat = q.2.toNat / 2^64 % 2^64 := by
    simp [unpackWord,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rw [eq]
  omega

theorem deepAway (p : P) (c : DCell) : Away p (deepQuery c) := by
  by_cases hf : (frame (deepQuery c)).isSome
  · exact framedAway p _ hf
  have hz : (deepQuery c).1 = 0 := rfl
  have low : (unpackWord (deepQuery c).2 0).toNat % 256 = 231 := by
    have eq : (unpackWord (deepQuery c).2 0).toNat = (deepQuery c).2.toNat % 2^64 := by
      simp [unpackWord,BitVec.extractLsb'_toNat]
    rw [eq,Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64),← encode_eq]
    exact deep_low c
  have row : (unpackWord (deepQuery c).2 1).toNat / 2^26 % 64 = c.1.2.1.val := by
    rw [wordRow,← encode_eq]
    unfold cellVal
    rw [Bottom.row_field]
  have hit : deepPlace (deepQuery c) = some ((unpackWord (deepQuery c).2 0).toNat / 256) := by
    unfold deepPlace
    rw [if_neg hf,if_neg (not_not.mpr hz),row,if_pos ⟨low,c.1.2.1.property⟩]
  unfold Away
  rw [deep_row_none hit]
  simp

theorem snapshotRead (p : P) (h : Hash) (q : Query) (mem : q ∈ D) (away : Away p q) :
    snapshot p D h q = h q := if_pos ⟨mem,away⟩

#print axioms framedAway
#print axioms wordRow
#print axioms deepAway
#print axioms snapshotRead
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
