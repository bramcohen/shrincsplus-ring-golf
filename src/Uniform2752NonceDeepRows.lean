import Uniform2752NonceSeedKey

/-! Discharge every row equation for the physical signer search. See NonceBeforeOwner2752.md. -/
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
open _root_.Alias29.U2752.Verifier (Unary Forward)
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

open _root_.Alias29.U2752.Signer.Scan (RingRows Stores)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin
  (SeedPort seedPacket keyRegs readSeedValue seedRegs)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid Front Launch Retained RowRead)
open _root_.Alias29.U2752.Verifier (Unpack)
open Installed (U seedCell sampled)
variable {x : Paid} {d w₀ z s t u a b v m : MachineState} {y k : ℕ}

def rowNodes (p : Position) (u : Loc → Lab) (j i : ℕ) : Unary.Node :=
  if ok : 2 ≤ j ∧ j ≤ 45 then limbs (u (p,⟨j,ok⟩,⟨i%2049,Nat.mod_lt _ (by decide)⟩,0))
  else ⟨0,0,0⟩

theorem rowNodeAt (p : Position) (u : Loc → Lab) (j i : ℕ)
    (hj : 2 ≤ j ∧ j ≤ 45) (hi : i < 2049) :
    rowNodes p u j i = limbs (u (p,⟨j,hj⟩,⟨i,hi⟩,0)) := by
  have eq : (⟨i%2049,Nat.mod_lt _ (by decide)⟩ : Site) = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [rowNodes,dif_pos hj,eq]

open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (Packets)
open Stores.RingMeta (slot item read_digits)
open Uniform2754.Calls (cap)

theorem signerRows (f : Front x d w₀ y u z a b) (meta : Stores.RingMeta.Ordinary z m) :
    RowRead.AllRows x.h (height x.p).value.toNat (Stores.RingMeta.header z) m
      (rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h)) := by
  have head : (Stores.RingMeta.header z).toNat = 231+(widen (packed x.p)).val*2^8 := by
    apply physicalHeader (p := x.p)
    have lim := Packets.pos_lt x.p
    change (Stores.RingMeta.header z).toNat = 256 * Packets.pos x.p + 231
    rw [Stores.RingMeta.header,BitVec.toNat_or,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,RingRows.ringPosition f.ring,Nat.mod_eq_of_lt (by omega)]
    change (Packets.pos x.p * 2^8 ||| 231) = _
    rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 231 < 2^8 by decide),
      Nat.shiftLeft_eq]
    omega
  refine ⟨meta.head,meta.pad,?_,?_,?_⟩
  · intro j hj
    have sm : cap j < 2^8 := by unfold cap; split_ifs <;> decide
    rw [RingRows.degree,Forward.rowCap,if_neg hj.ne,if_neg hj.ne]
    change (extractByte (m.getMem (slot j)) 5).toNat = _
    rw [meta.saved j (by omega),item,(read_digits _ _ _ _ _ _).1,
      f.ring.parameters.caps j hj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm]
  · intro i hi state port
    have sm := hi.trans_le (RingRows.width_max _ _)
    let c : Site := ⟨i,sm⟩
    have e := portRead x.h x.sk _ _ head c port meta.head meta.pad (portKey f meta port)
    rw [e,rowNodeAt _ _ 45 i (by decide) sm]
    exact seedClose (sampled x.sk x.h) x.h head c
  · intro j lo lt i hi
    have sm := hi.trans_le (RingRows.width_max _ _)
    rw [rowNodeAt _ _ (j+1) (2*i%2049) (by omega) (Nat.mod_lt _ (by decide)),
        rowNodeAt _ _ (j+1) ((2*i+1)%2049) (by omega) (Nat.mod_lt _ (by decide)),
        rowNodeAt _ _ j i ⟨lo,lt.le⟩ sm]
    exact parentClose (sampled x.sk x.h) x.h head ⟨j,lo,lt.le⟩ ⟨i,sm⟩ lt

#print axioms rowNodeAt
#print axioms signerRows

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
