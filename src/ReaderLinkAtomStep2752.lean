import ReaderLinkPackets2752
import SignLogUpperQueries2752
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Wire


namespace AtomStep
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.Digest (Place)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (load read_query six_answer repeat_header)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame msg frame_eq)

variable (I : Inputs) (k : Fin 3) (p : Place)

theorem heads (a : Atom) :
    (unpackWord (a.query (load I) k p).2 0).toNat = a.word (load I) k ∧
    (unpackWord (a.query (load I) k p).2 1).toNat = upperDigits p k.castSucc := by
  simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    Atom.read,Nat.mul_zero,Nat.mul_one,pow_zero,Nat.div_one]
  exact ⟨(a.parts (load I) k p).1,(a.parts (load I) k p).2.1⟩

theorem classify_atom (a : Atom) :
    classifyQuery (a.query (load I) k p) =
      classifyWords (a.word (load I) k) (upperDigits p k.castSucc) := by
  have unframed : frame (a.query (load I) k p) = none := by
    cases e : frame (a.query (load I) k p) with
    | none => rfl
    | some pair =>
      exfalso
      have eq := frame_eq.mp e
      have val := query_word 1 (by decide)
        (Short2755.Primary.RootGame.Alias29.External.Projection.words pair.1 pair.2)
        (j := 0) (by decide)
      unfold msg at eq
      rw [eq] at val
      have h := (heads I k p a).1
      rw [val] at h
      have bad : 3 = a.word (load I) k := h
      have low := (a.fields (load I) k).2.1
      rw [← bad] at low
      contradiction
  rw [classifyQuery,unframed]
  simp only [Option.isSome_none,Bool.false_eq_true,if_false]
  rw [if_neg (not_not.mpr (show (a.query (load I) k p).1 = 0 from rfl)),
    (heads I k p a).1,(heads I k p a).2]

variable (j : Fin 1024) (n : Fin 8)

theorem first_fields :
    let q := (Atom.first j n).query (load I) k p
    classifyQuery q = .htLeafFirst k.val (upperDigits p k.castSucc) j.val ∧
      nonceOf q = n.val := by
  have e : (Atom.first j n).word (load I) k =
      1 * 2^8 + k.val * 2^12 + j.val * 2^16 + 0 * 2^28 + n.val * 2^33 +
        (load I j).1.val * 2^40 := by rw [Atom.word]; omega
  constructor
  · rw [classify_atom,words_tag0 e (by decide) (by omega) (by omega) (by decide)
      (by omega) (load I j).1.isLt (.inr (.inl rfl)) (fun h => absurd h (by decide))]
    all_goals rfl
  · rw [nonceOf,(heads I k p _).1,e]
    omega

theorem again_fields (x : BitVec 256) :
    let q := (Atom.again j n x).query (load I) k p
    classifyQuery q = .htLeafAgain k.val (upperDigits p k.castSucc) j.val ∧
      nonceOf q = n.val := by
  have e : (Atom.again j n x).word (load I) k =
      9 * 2^8 + k.val * 2^12 + j.val * 2^16 + 0 * 2^28 + n.val * 2^33 +
        0 * 2^40 := by rw [Atom.word]; omega
  constructor
  · rw [classify_atom,words_tag0 e (by decide) (by omega) (by omega) (by decide)
      (by omega) (by decide) (.inr (.inr (.inl rfl))) (fun h => absurd h (by decide))]
    all_goals rfl
  · rw [nonceOf,(heads I k p _).1,e]
    omega

theorem atom_step (x : BitVec 256) :
    step ((Atom.first j n).query (load I) k p) x =
      some ((Atom.again j n x).query (load I) k p) := by
  rw [step,(first_fields I k p j n).1]
  apply congrArg some
  unfold leafNext
  apply read_query
  · have head := repeat_header _ (load I) k j n x (heads I k p (.first j n)).1
    unfold _root_.Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.tag at head
    simp only [if_true,BitVec.add_assoc]
    exact head
  · exact (heads I k p (.first j n)).2
  · exact six_answer x

#print axioms heads
#print axioms classify_atom
#print axioms first_fields
#print axioms again_fields
#print axioms atom_step
end AtomStep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
