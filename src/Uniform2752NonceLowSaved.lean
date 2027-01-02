import Uniform2752NonceLowDescent

/-! See ReaderLowSaved2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin
  (SeedPort seedPacket keyRegs readSeedValue seedRegs)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid Front Launch Retained)
open Installed (U seedCell sampled)
variable {x : Paid} {d w₀ z s t u a b v m : MachineState} {y k : ℕ}

open _root_.Alias29.U2752.Signer.Scan.RingRows (Frame degree width width_max)
open _root_.Alias29.U2752.Signer.Scan.RingRows.LogCharge (Tags)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (Computed target atWord cell labelPair)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (Params AllAt childFits label_move)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (active other atWord_move layer)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (RowWay RowInput DescentLog)
open Uniform2752.Digest (Accepted)

open _root_.Alias29.U2752.Signer.PackValue (addr)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (OwnerInputs)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (OrdinaryRows ordinaryNode)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (cellSlot slot_source)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (fromWords copyWords depth_eq params)

def lowSlot (A : Accepted) (p : Position) (u : Loc → Lab) (i : ℕ) : _root_.Alias29.U2752.Verifier.Unary.Node :=
  if i = 1 then degreeNode p u 45 (active A 45) (_root_.Alias29.U2752.Verifier.Forward.value A 46+13)
  else degreeNode p u (i-2) (other A (i-2)) (_root_.Alias29.U2752.Verifier.Forward.value A (i-2))

theorem lowSaved {d' w' z' : MachineState} (ret : Retained x d' w' z' s t)
    (rows : OrdinaryRows x a) (held : OwnerInputs a s)
    (i : ℕ) (range : i = 1 ∨ 4 ≤ i ∧ i < 48) :
    ordinaryNode s (addr i) = lowSlot ret.a (widen (packed x.p))
      (U (sampled x.sk x.h) x.h) i := by
  obtain ⟨d,w,y,u,z,b,f,launch,log⟩ := rows.logged
  obtain ⟨v,⟨m,r,meta,input,path,_,out⟩,kept⟩ := log
  rw [← depth_eq ret] at path input out
  have done := signerDescent ret f launch meta path le_rfl (params ret f launch meta)
    (fun _ _ => rfl) input (fun h => by omega) ⟨fun h => by omega,fun _ h l => by omega⟩
  have keep := kept.inputs.trans held
  rw [← fromWords,keep.triple i (by omega),fromWords,lowSlot]
  rcases range with rfl|range
  · rw [if_pos rfl]
    exact (copyWords out.field).trans (done.guard (by decide))
  · rw [if_neg (by omega)]
    have ptr : addr i = _root_.Alias29.U2752.Signer.Scan.Row2.dst .siblings (i-2-2) := by
      rw [addr,_root_.Alias29.U2752.Signer.Scan.Row2.dst,_root_.Alias29.U2752.Signer.Scan.Row2.word]
      congr 1
      omega
    have data := copyWords (out.sibling (i-2-2) (by omega))
    rw [slot_source,show i-2-2+2 = i-2 by omega,← cellSlot] at data
    rw [ptr]
    exact data.trans (done.sibling (i-2) (by omega) (by omega))

#print axioms lowSaved
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
