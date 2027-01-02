import ReaderLinkPackets2752
import ReaderLinkAtomStep2752
import ReaderLinkTipRecord2752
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


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open _root_.Alias29.Images.FieldTree (hiMaskOf)

theorem leaf_input_low (p : Packet) :
    w0 (p.query) % 4096 = 256 := by
  have hl := p.layer.isLt
  have hf : p.leaf % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hn := p.nonce_lt
  have hm := p.mask_lt
  have e : (p.input 0).toNat = 1 * 2^8 + p.layer.val * 2^12 + (p.leaf % 4096) * 2^16 +
      0 * 2^28 + p.nonce.val * 2^33 + hiMaskOf p.nodes * 2^40 := by
    rw [p.input_head, BitVec.toNat_ofNat, Packet.head]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [w0,p.query_eq,query_word 1 le_rfl (p.input) (show 0 < 8 * 1 by decide),e]
  omega

theorem leaf_repeat_low (p : Packet) (a : BitVec 256) :
    w0 (p.repeatQuery a) % 4096 = 2304 := by
  have hl := p.layer.isLt
  have hf : p.leaf % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hn := p.nonce_lt
  have e : (p.again a 0).toNat = 9 * 2^8 + p.layer.val * 2^12 + (p.leaf % 4096) * 2^16 +
      0 * 2^28 + p.nonce.val * 2^33 + 0 * 2^40 := by
    rw [p.again_head, BitVec.toNat_ofNat, Packet.head]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [w0,p.repeatQuery_eq,query_word 1 le_rfl (p.again a) (show 0 < 8 * 1 by decide),e]
  omega

open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp taggedInputs)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)

variable {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    {j : PaidCell D p l} {v : Ans}

theorem decode_first (record : paidHit p l t c r b) (reply : r j = some v)
    (P : Packet) (eq : j.val.val = P.query) :
    let I := taggedInputs (layerNumber l) p t
    ∃ (f : Fin 1024) (n : Fin 8),
      (layerNumber l).val = P.layer.val ∧ upperDigits p (layerNumber l).castSucc = P.tree.toNat ∧
      f.val = P.leaf % 4096 ∧ n.val = P.nonce.val ∧
      P.query = (Atom.first f n).query (load I) (layerNumber l) p := by
  intro I
  have low := leaf_input_low P
  rcases record.tip_record reply with join | offer | ⟨f,n,k,x,hk,_,same | again⟩
  · rw [eq] at join
    omega
  · rw [eq] at offer
    omega
  · have packet := eq.symm.trans (same.trans hk)
    obtain ⟨cls,num⟩ := leaf_input P
    rw [packet,(first_fields I (layerNumber l) p f n).1] at cls
    rw [packet,(first_fields I (layerNumber l) p f n).2] at num
    obtain ⟨lay,tree,idx⟩ := PacketKind.htLeafFirst.inj cls
    exact ⟨f,n,lay,tree,idx,num,packet⟩
  · have cls := (leaf_input P).1
    rw [eq.symm.trans again,(again_fields I (layerNumber l) p f n x).1] at cls
    cases cls

theorem decode_repeat (record : paidHit p l t c r b) (reply : r j = some v)
    (P : Packet) (a : Ans) (eq : j.val.val = P.repeatQuery a) :
    let I := taggedInputs (layerNumber l) p t
    ∃ (f : Fin 1024) (n : Fin 8) (k : PaidCell D p l) (x : Ans),
      (layerNumber l).val = P.layer.val ∧ upperDigits p (layerNumber l).castSucc = P.tree.toNat ∧
      f.val = P.leaf % 4096 ∧ n.val = P.nonce.val ∧
      k.val.val = (Atom.first f n).query (load I) (layerNumber l) p ∧
      r k = some x ∧ step k.val.val x = some (P.repeatQuery a) := by
  intro I
  have low := leaf_repeat_low P a
  rcases record.tip_record reply with join | offer | ⟨f,n,k,x,hk,hx,same | again⟩
  · rw [eq] at join
    omega
  · rw [eq] at offer
    omega
  · have cls := (leaf_repeat P a).1
    rw [eq.symm.trans (same.trans hk),(first_fields I (layerNumber l) p f n).1] at cls
    cases cls
  · have packet := eq.symm.trans again
    obtain ⟨cls,num⟩ := leaf_repeat P a
    rw [packet,(again_fields I (layerNumber l) p f n x).1] at cls
    rw [packet,(again_fields I (layerNumber l) p f n x).2] at num
    obtain ⟨lay,tree,idx⟩ := PacketKind.htLeafAgain.inj cls
    refine ⟨f,n,k,x,lay,tree,idx,num,hk,hx,?_⟩
    rw [hk,atom_step,packet]

#print axioms leaf_input_low
#print axioms leaf_repeat_low
#print axioms decode_first
#print axioms decode_repeat
end AtomStep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
