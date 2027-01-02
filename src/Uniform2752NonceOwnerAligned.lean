import Uniform2752NonceOwnerEndpoint

/-! See ReaderOwnerAligned2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open MenuRisk (Width)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ReturnedOffer)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

abbrev OwnerLabels (p : P) := Width.Labels (width p) Alphabet

structure AlignedOffer {p : P} (e : Snapshot p) (L : OwnerLabels p)
    (x : Paid) (i : MachineState) : Prop where
  hit : ∃ u b j, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.PairedHit x u b i j ∧ e = Ordered.endpoint p b j
  values : ∀ o t m, e.present o t m → ∀ d, PaidVector p x o t d m = L o t d m

theorem AlignedOffer.transfer {p : P} {e r : Snapshot p} {L : OwnerLabels p}
    {x : Paid} {v i : MachineState} (c : AlignedOffer e L x i)
    (out : ReturnedOffer x v i) (a : r.AtOffer x v i) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.TreeEq (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.D x) v e.after ∧ r.present = e.present ∧ r.pick = e.pick := by
  obtain ⟨u,b,j,pair,eq⟩ := c.hit
  obtain ⟨_,_,present,pick⟩ := a.atEndpoint pair
  rw [eq]
  exact ⟨out.ownerTrees.1.trans pair.ownerTrees.2,present,pick⟩

#print axioms AlignedOffer.transfer
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
open Short2755.Primary.RootGame.FitsCert (P)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

theorem Receipt.Shared.alignedCells {l r : Receipt} {p : P}
    {e : Count.Snapshot p} {L : Count.OwnerLabels p}
    (same : l.Shared r) (pos : l.x.p = p)
    (left : Count.AlignedOffer e L l.x l.i) (right : Count.AlignedOffer e L r.x r.i) :
    l.PaidCells r := by
  have one : ∃ A : Count.Snapshot p, A.AtOffer l.x l.v l.i := by
    rw [← pos]
    exact Count.snapshotAtOffer l.offer
  have two : ∃ B : Count.Snapshot p, B.AtOffer r.x r.v r.i := by
    rw [← pos,same.place]
    exact Count.snapshotAtOffer r.offer
  obtain ⟨A,a⟩ := one
  obtain ⟨B,b⟩ := two
  obtain ⟨lt,live,lp⟩ := left.transfer l.offer a
  obtain ⟨rt,_,rp⟩ := right.transfer r.offer b
  unfold _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.D at rt
  rw [← same.place] at rt
  have tree := lt.trans rt.symm
  refine same.ownerCells a b ?_ ?_ tree (same.queryOfTree tree)
  · intro o t
    rw [lp,rp]
  · intro o t m mem d
    rw [live] at mem
    exact (left.values o t m mem d).trans (right.values o t m mem d).symm

#print axioms Receipt.Shared.alignedCells
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
