import Uniform2752ReaderInputBill
import Uniform2752ReaderLogBoard
import Uniform2752ReaderFamilyHit

/-! Supply the input-count premise of reader_pay for the replayed
four-family reader. Counts concern actual input events only. Their
averaged bounds remain separate from this pointwise statement. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)
open ReaderService.InputBill
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
open Uniform2754.Compiler.Tape.ReaderService.Four (charged)

structure FourLeaf (V : Type) where
  carry : Carry point2752
  coins : Coins
  data : ReaderService.Four SignerLog.sub.sizes V
  setup : ReaderService.Four.Setup SignerLog.sub.sizes

namespace FourLeaf
variable {V : Type} (p : FourLeaf V)

def prepared : PreparedLeaf := ⟨p.carry,p.coins,p.data.board p.setup⟩

private theorem nonzero :
    Uniform2754.Menu.m ≠ 0 ∧ floorQ ≠ 0 ∧ rateV ≠ 0 ∧ rateP0 ≠ 0 ∧ rateC ≠ 0 := by
  decide +kernel

private theorem deep_billed (b : Bid) (l : Loc) (e : b.lowFee = SitePlan.deepPrice l) :
    billed b := by
  left
  unfold low
  rw [e, SitePlan.deepPrice]
  split
  · exact nonzero.2.1
  split
  · exact nonzero.2.2.1
  · exact nonzero.1

private theorem other_billed (j : Fin 4) (b : Bid) (h : charged j b) : billed b := by
  match j, h with
  | ⟨0,_⟩, e =>
    change b.lowFee = Uniform2754.Menu.m at e
    exact Or.inl (fun z => nonzero.1 (e.symm.trans z))
  | ⟨1,_⟩, e => exact Or.inr (Or.inl e)
  | ⟨2,_⟩, e => exact False.elim e
  | ⟨3,_⟩, e =>
    change b.highFee = rateP0 ∨ b.highFee = rateC at e
    right; right
    intro z
    rcases e with e | e
    · exact nonzero.2.2.2.1 (e.symm.trans z)
    · exact nonzero.2.2.2.2 (e.symm.trans z)

variable (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (g : Game Answer)
    {q : ℕ} (u : ReaderAtom q)

def bid := p.prepared.routed.active.offerAt (machinePrograms SignerLog.sub) a g u
  p.prepared.routed.proposedBy

theorem priced (cq : p.data.ChainQueries) (clear : Gated.Clear p.data.gates)
    (rs : RecShape p.data.R) (us : UpShape p.data.U) (i : Fin (q-4))
    (hit : p.prepared.input a g u i.val) : billed (p.bid a g u i) := by
  let o := PreparedLeaf.opened g u
  rcases hit with deep | other
  · obtain ⟨r,k,es,rel,c,μ,read,fresh,found,missed⟩ := deep
    have gd := p.data.disjoint p.setup.base o rs us
    exact deep_billed _ c.1 (p.prepared.input_price a g u clear gd i read fresh found missed)
  · obtain ⟨r,k,es,rel,s,read,fresh,found,event⟩ := other
    obtain ⟨plain,paid⟩ := p.data.price p.setup cq clear rs us o (q := r) (s := s)
      found (es := es) event
    have eq := p.prepared.routed.active.quoted_at (machinePrograms SignerLog.sub) a g u
      p.prepared.routed.route p.prepared.routed.leaf.desk i
      ((p.prepared.replay a g u clear i).trans read) plain fresh
    exact (congrArg billed eq).mpr (other_billed s.1 _ paid)

theorem input_count (cq : p.data.ChainQueries) (clear : Gated.Clear p.data.gates)
    (rs : RecShape p.data.R) (us : UpShape p.data.U) :
    let b := p.bid a g u
    let h := p.prepared.input a g u
    ind (∃ i < q-4, h i) ≤ InputBill.count b h InputBill.low + InputBill.count b h InputBill.mid +
      InputBill.count b h InputBill.high :=
  InputBill.cover _ _ (p.priced a g u cq clear rs us)

end FourLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
