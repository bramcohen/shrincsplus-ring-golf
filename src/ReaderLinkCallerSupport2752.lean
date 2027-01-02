import ReaderLinkBlockWitness2752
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




open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (readTarget rowIndex)
open _root_.Alias29.U2752.MaskClasses (row2752 kindRow htOfKind)

open _root_.Uniform2752.GiveUp.LogRows (addr)
open _root_.Uniform2752.Reuse.Mask (treeAddr)
open _root_.Uniform2752.Reuse.Mask.LogRows (Cylinders)
open _root_.Uniform2752.Reader.PaidCylinder (callerReads)
open RiscvZkvm.Rv64

theorem caller_pair (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) {R : Records} (stores : Stores R p l t r)
    (record : paidHit p l t c r b)
    {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d w u o : MachineState} {y : ℕ}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d w) (entry : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TaggedLeaf x.h l o t)
    (matched : Cylinders.matchesBlock r (fun j => x.h j.val.val))
    (P : Packet) (a : Ans) (valid : treeAddr P.layer.val P.tree.toNat ≠ none) :
    (P.query ∈ callerReads x.h l o → R.slot P = some P.query ∧ x.h P.query = R.W P.query) ∧
    (P.repeatQuery a ∈ callerReads x.h l o →
      ∃ q, R.slot P = some q ∧ step q (R.W q) = some (P.repeatQuery a)) := by
  obtain ⟨z,hz⟩ : ∃ z, treeAddr P.layer.val P.tree.toNat = some z := by    cases e : treeAddr P.layer.val P.tree.toNat with    | none => exact (valid e).elim    | some z => exact ⟨z,rfl⟩
  constructor
  · intro mem
    have rowQ : row2752 P.query ≠ none := by
      simp only [row2752,kindRow,(leaf_input P).1,htOfKind,hz]
      exact Option.some_ne_none _
    obtain ⟨j,eq,hit⟩ := record.caller_support hb launch entry same carry tag matched mem rowQ
    exact first_at_slot stores record hit P eq
  · intro mem
    have rowQ : row2752 (P.repeatQuery a) ≠ none := by
      simp only [row2752,kindRow,(leaf_repeat P a).1,htOfKind,hz]
      exact Option.some_ne_none _
    obtain ⟨j,eq,hit⟩ := record.caller_support hb launch entry same carry tag matched mem rowQ
    exact repeat_at_slot stores record hit P a eq

#print axioms caller_pair
end AtomStep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
