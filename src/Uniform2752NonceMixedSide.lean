import ReaderPhysicalWidths2752
import OwnerMenuCall2752

/-! The current menu probe supplies a bounded rank. See NonceMixedSide2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid OrdinaryRows tipLimit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Slot History)
open _root_.Alias29.U2752.Signer.OwnerTip (w small)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem mixedSide {x : Paid} {h : Height} {L : Finset (Slot h)}
    {a s z : MachineState} {pc : BitVec 64} {F B N : ℕ}
    (rows : OrdinaryRows x a) (hist : History x.h x.p a L s)
    (entry : _root_.Alias29.U2752.Signer.OwnerMenu.Entry z pc F B N) (bound : N < tipLimit h)
    (size : (width x.p).owners = h.count) (i : Fin 2) (k : Fin 25)
    (key : (s.getByte ((_root_.Alias29.U2752.Signer.OwnerMenu.args z F B N).table i.val)).toNat = k.val) :
    k.val < (width x.p).length ⟨i.val,by omega⟩ ∧ SquareTable.Correct s := by
  obtain ⟨_,_,_,_,_,_,front,_,_⟩ := rows.logged
  let input : ShrincsGolf.Input sub.sizes .sign := (x.sk,x.m)
  have high := front.tableHigh.trans hist.copy.tableHigh
  let g := _root_.Alias29.U2752.Signer.OwnerMenu.args z F B N
  have address : g.table i.val = w (0xffb400+(2*N+i.val)) := by
    have hn := entry.count
    have off : g.off.toNat = 32*N := small (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [entry.valid.table_nat i.isLt,off,small (by omega)]
    omega
  refine ⟨SquareTable.bounded (p := x.p) (t := ⟨i.val,by omega⟩)
    input high h size i.isLt k N bound ?_,SquareTable.preserve (SquareTable.initial input)
      (fun q lo _ => high q (by omega))⟩
  change k.val = (s.getByte (w (0xffb400+(2*N+i.val)))).toNat
  rw [← address]
  exact key.symm

#print axioms mixedSide
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
