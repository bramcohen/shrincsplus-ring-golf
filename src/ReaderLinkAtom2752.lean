import ReaderLinkSelected2752
import SignLogUpperHeaders2752

/-! ReaderLinkAtom2752. -/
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
open _root_.Alias29.U2752.LogHeap.Logical (Inputs)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (load read_query repeat_header six_answer)
open _root_.Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open _root_.Uniform2752.GiveUp.LogRows (upperDigits)
open _root_.Uniform2752.Digest (Place)
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg)

namespace PaidAtom
variable (I : Inputs) (k : Fin 3) (p : Place) (j : Fin 1024) (n : Fin 8)

abbrev first := (Atom.first j n).query (load I) k p
abbrev again (x : BitVec 256) := (Atom.again j n x).query (load I) k p

theorem header :
    (unpackWord (first I k p j n).2 0).toNat = (Atom.first j n).word (load I) k ∧
    (unpackWord (first I k p j n).2 1).toNat = upperDigits p k.castSucc := by
  have parts := (Atom.first j n).parts (load I) k p
  simp only [first, unpackWord, BitVec.extractLsb'_toNat, Atom.read, Nat.shiftRight_eq_div_pow,
    Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one]
  exact ⟨parts.1,parts.2.1⟩

theorem classified :
    classifyQuery (first I k p j n) =
      .htLeafFirst k.val (upperDigits p k.castSucc) j.val ∧
    nonceOf (first I k p j n) = n.val := by
  obtain ⟨lo,hi⟩ := header I k p j n
  have no : frame (first I k p j n) = none := by
    cases e : frame (first I k p j n) with
    | none => rfl
    | some r =>
      have m := frame_eq.mp e
      have h := query_word 1 (by decide)
        (Short2755.Primary.RootGame.Alias29.External.Projection.words r.1 r.2) (j := 0) (by decide)
      unfold msg at m
      rw [m] at h
      rw [h] at lo
      have wrong : 3 = (Atom.first j n).word (load I) k := lo
      simp only [Atom.word] at wrong
      omega
  constructor
  · have one : (first I k p j n).1 = 0 := rfl
    have form : (Atom.first j n).word (load I) k =
        1 * 2^8 + k.val * 2^12 + j.val * 2^16 + 0 * 2^28 + n.val * 2^33 +
        ((load I) j).1.val * 2^40 := by
      simp only [Atom.word]
      omega
    rw [classifyQuery,no,if_neg (by decide),if_neg (not_not.mpr one),lo,hi]
    rw [words_tag0 form (by decide) (by omega) (by omega) (by decide)
      (by omega) ((load I) j).1.isLt (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))]
    rfl
  · rw [nonceOf,lo,Atom.word]
    have hn := n.isLt
    have hj := j.isLt
    have hk := k.isLt
    omega

theorem step_first (x : BitVec 256) :
    step (first I k p j n) x = some (again I k p j n x) := by
  rw [step,(classified I k p j n).1]
  change some (leafNext (first I k p j n) x) = _
  apply congrArg some
  unfold leafNext again
  apply read_query
  · change (((((unpackWord (first I k p j n).2 0) <<< (24 : ℕ)) >>> (24 : ℕ)) +
        1024#64 + 1024#64) : BitVec 64).toNat = _
    rw [BitVec.add_assoc, show 1024#64 + 1024#64 = 2048#64 from rfl]
    exact repeat_header _ _ _ _ _ x (header I k p j n).1
  · exact (header I k p j n).2
  · exact six_answer x

theorem prescribed_repeat (R : Records) (v : Packet) (x : BitVec 256)
    (slot : R.slot v = some (first I k p j n))
    (repeatEq : again I k p j n (R.W (first I k p j n)) = v.repeatQuery x) :
    (∃ q, R.slot v = some q ∧ step q (R.W q) = some (v.repeatQuery x)) ∧
    x = R.W (first I k p j n) := by
  have go := step_first I k p j n (R.W (first I k p j n))
  rw [repeatEq] at go
  exact ⟨⟨_,slot,go⟩,(step_payload _ _ _ (leaf_steps v x x).1).symm.trans
    (step_payload _ _ _ go)⟩

#print axioms header
#print axioms classified
#print axioms step_first
#print axioms prescribed_repeat
end PaidAtom
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
