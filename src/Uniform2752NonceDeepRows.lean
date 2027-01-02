import Uniform2752NonceSeedKey

/-! Discharge every row equation for the physical signer search. See NonceCount2752.md. -/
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

def rowNodes (p : Position) (u : Loc → Lab) (j i : ℕ) : _root_.Alias29.U2752.Verifier.Unary.Node :=
  if ok : 2 ≤ j ∧ j ≤ 45 then limbs (u (p,⟨j,ok⟩,⟨i%2049,Nat.mod_lt _ (by decide)⟩,0))
  else ⟨0,0,0⟩

theorem rowNodeAt (p : Position) (u : Loc → Lab) (j i : ℕ)
    (hj : 2 ≤ j ∧ j ≤ 45) (hi : i < 2049) :
    rowNodes p u j i = limbs (u (p,⟨j,hj⟩,⟨i,hi⟩,0)) := by
  have eq : (⟨i%2049,Nat.mod_lt _ (by decide)⟩ : Site) = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [rowNodes,dif_pos hj,eq]

theorem signerRows {d' w' z' : MachineState} (ret : Retained x d' w' z' s t)
    (f : Front x d w₀ y u z a b) (launch : Launch x d w₀)
    (meta : _root_.Alias29.U2752.Signer.Scan.Stores.RingMeta.Ordinary z m) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead.AllRows x.h ret.a m
      (rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h)) := by
  have head : (_root_.Alias29.U2752.Verifier.Unpack.tag ret.a).toNat = 231+(widen (packed x.p)).val*2^8 :=
    physicalHeader (p := x.p) (H := _root_.Alias29.U2752.Verifier.Unpack.tag ret.a) (ret.rowHeader f)
  have par := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead.params ret f launch meta
  constructor
  · intro i hi state port
    have sm := hi.trans_le (_root_.Alias29.U2752.Signer.Scan.RingRows.width_max _ _)
    let c : Site := ⟨i,sm⟩
    have e := portRead x.h x.sk _ _ head c port par.head par.pad (portKey f meta port)
    rw [e,rowNodeAt _ _ 45 i (by decide) sm]
    exact seedClose (sampled x.sk x.h) x.h head c
  · intro j lo lt i hi
    have sm := hi.trans_le (_root_.Alias29.U2752.Signer.Scan.RingRows.width_max _ _)
    rw [rowNodeAt _ _ (j+1) (2*i%2049) (by omega) (Nat.mod_lt _ (by decide)),
        rowNodeAt _ _ (j+1) ((2*i+1)%2049) (by omega) (Nat.mod_lt _ (by decide)),
        rowNodeAt _ _ j i ⟨lo,lt.le⟩ sm]
    exact parentClose (sampled x.sk x.h) x.h head ⟨j,lo,lt.le⟩ ⟨i,sm⟩ lt

#print axioms rowNodeAt
#print axioms signerRows

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
