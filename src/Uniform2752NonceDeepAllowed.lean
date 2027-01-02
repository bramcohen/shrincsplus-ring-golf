import Uniform2752NonceRealOperands
import ReaderPhysicalTransport2752

/-! Show every deep operand packet is permitted on its physical leaf. See NonceCount2752.md. -/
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

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (permitted)
open Installed (U form proto operands reply unfoldU sampled seedCell)
variable {p : P} {D : Finset Query} {g q : Hash} {sk : SecretKey}

theorem deepAllowed (l : Loc) (pos : l.1 = widen (packed p)) (xy : Lab × Lab) :
    permitted (.leaf p) (deepQuery (l,xy)) := by
  rcases l with ⟨pos',j,i,d⟩
  change pos' = _ at pos
  subst pos'
  obtain ⟨x,y⟩ := xy
  let H := BitVec.ofNat 64 (256 * _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p + 231)
  have tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p H := by
    have bound := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos_lt p
    unfold _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header H
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have e := deepAddress (physicalHeader tag) j i d _ (deepSerial j i d)
    (asTriple (limbs x)) (asTriple (limbs y)) (limbsSmall y)
  rw [projectLimbs,projectLimbs] at e
  rw [← e]
  exact _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.allowed tag

theorem deepSame (hb : Bank.book ⊆ D) (same : LocalReads D p g q)
    (l : Loc) (pos : l.1 = widen (packed p)) (xy : Lab × Lab) :
    g (deepQuery (l,xy)) = q (deepQuery (l,xy)) :=
  same _ (hb (Bank.included rfl)) (deepAllowed l pos xy)

theorem localOperands {l : Loc} {a b : Loc → Lab}
    (ih : ∀ k, Installed.height k < Installed.height l → k.1 = l.1 → a k = b k) :
    operands a l = operands b l := by
  unfold operands gen
  have ha : kind (proto a) l = form l := rfl
  have hb : kind (proto b) l = form l := rfl
  rw [ha,hb]
  cases e : form l with
  | unary k =>
    have pos : k.1 = l.1 := by
      unfold form kind at e
      split_ifs at e <;> cases e <;> rfl
    exact Prod.ext (ih k (Installed.unary_lt e) pos) rfl
  | pair x y =>
    have pos : x.1 = l.1 ∧ y.1 = l.1 := by
      unfold form kind at e
      split_ifs at e <;> cases e <;> exact ⟨rfl,rfl⟩
    exact Prod.ext (ih x (Installed.pair_lt e).1 pos.1) (ih y (Installed.pair_lt e).2 pos.2)
  | seed | out => rfl

#print axioms deepAllowed
#print axioms deepSame
#print axioms localOperands

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
