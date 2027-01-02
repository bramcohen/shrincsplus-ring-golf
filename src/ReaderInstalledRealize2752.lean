import ReaderInstalledIndices2752
import ReaderInstalledGenuine2752
import ReaderInstalledQuery2752

/-! See ReaderInstalledProducer2752 §31. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open OracleComp ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open _root_.Alias29.U2752.Verifier
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (Nodes chainLen childrenAt Equations inputRad)
open Uniform2754.Calls.Wire (Position)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

open Uniform2752.Digest (Accepted)
open _root_.Alias29.U2752.Signer.Scan.RingRows (w width_max)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery seedNode)
variable {H : Hash} {sk : SecretKey} {u : Loc → Lab}

def privateLab (sk : SecretKey) : Lab :=
  ⟨sk.toNat / 2^128,by have := sk.isLt; omega⟩

theorem privateHigh (sk : SecretKey) : (Unpack.node (privateLab sk).val).high = 0 := by
  apply BitVec.eq_of_toNat_eq
  have := sk.isLt
  simp only [privateLab,Unpack.node,BitVec.toNat_ofNat,BitVec.toNat_zero]
  omega

theorem Genuine.equations (g : Genuine H sk u) (A : Accepted) (p : Position)
    (head : (Unpack.tag A).toNat = 231 + p.val * 2^8) :
    Equations H A (Unpack.node (privateLab sk).val).lo
      (Unpack.node (privateLab sk).val).mid (asNodes u p) := by
  constructor
  · intro i inside
    let c : Bottom.Site := ⟨i,inside.trans_le (width_max _ _)⟩
    let l : Loc := (p,Bottom.row45,c,35)
    have e := g.seed l (formSeed ⟨rfl,rfl⟩)
    have pkt : Unary.query (Unpack.tag A) (w (initial i 45) + w (256*35))
        (Unpack.node (privateLab sk).val) = deepQuery (seedCell sk l) :=
      unaryDeep l (privateLab sk) head (deepTag Bottom.row45 c 35)
    have node : (⟨(Unpack.node (privateLab sk).val).lo,
        (Unpack.node (privateLab sk).val).mid,0⟩ : Unary.Node) =
        Unpack.node (privateLab sk).val := by
      rw [← privateHigh sk]
    rw [node,pkt]
    exact (asNodes_read u p Bottom.row45 c 35).trans e
  · intro j low high i inside
    let r : Bottom.Row := ⟨j,low,high.le⟩
    let c : Bottom.Site := ⟨i,inside.trans_le (width_max _ _)⟩
    let r' : Bottom.Row := ⟨j+1,by omega⟩
    let l : Loc := (p,r,c,Bottom.cap r)
    let a : Loc := (p,r',Bottom.child c false,0)
    let b : Loc := (p,r',Bottom.child c true,0)
    have e := g.pair l a b (formPair p r c high)
    have cap : chainLen j = (Bottom.cap r).val := chainCap r
    have args : childrenAt (asNodes u p) j i =
        (Unpack.node (u a).val,Unpack.node (u b).val) :=
      Prod.ext (asNodes_read u p r' (Bottom.child c false) 0)
        (asNodes_read u p r' (Bottom.child c true) 0)
    have pkt := pairDeep l (u a) (u b) head (deepLane r c (Bottom.cap r))
    rw [cap,args]
    exact (asNodes_read u p r c (Bottom.cap r)).trans
      (e.trans (congrArg (fun q => Unary.decode (H q) 131) pkt.symm))
  · intro j low high i inside k hk
    let r : Bottom.Row := ⟨j,low,high⟩
    let c : Bottom.Site := ⟨i,inside.trans_le (width_max _ _)⟩
    have lt : k < (Bottom.cap r).val := hk.trans_eq (chainCap r)
    have bound := (Bottom.cap r).isLt
    let d : Bottom.Degree := ⟨k,by omega⟩
    let n : Bottom.Degree := ⟨k+1,by omega⟩
    let l : Loc := (p,r,c,d)
    let a : Loc := (p,r,c,n)
    have e := g.unary l a (formUnary p r c d lt)
    have pkt := unaryDeep l (u a) head (deepTag r c d)
    have rad : (if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 135 else 131 : BitVec 64) =
        inputRad j (k+1) := by
      change (if j = 45 ∧ k = 34 then _ else _) = _
      unfold inputRad
      split_ifs <;> first | rfl | omega
    rw [rad,← pkt] at e
    have arg : asNodes u p j i (k+1) = Unpack.node (u a).val := asNodes_read u p r c n
    rw [arg]
    exact (asNodes_read u p r c d).trans e

#print axioms privateHigh
#print axioms Genuine.equations
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
