import ReaderPhysicalAvailable2752

/-! ReaderPhysicalTransport2752.md. Replay the eight reads on the retained leaf. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf _root_.Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (widen)
open Physical (packed)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (permitted)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] Bank.book

def LocalReads (D : Finset Query) (p : P) (q g : Hash) :=
  ∀ u ∈ D, permitted (.leaf p) u → q u = g u

variable {p z : P} {D : Finset Query} {q g : Hash} {f : Fill}
  {sk : SecretKey} {zeros : Zeros p} {o : Owner p} {t : Fin 6} {i : Rank p t}

theorem readsOff (ne : z ≠ p) (agree : ∀ u ∈ D, Away p u → q u = g u) :
    LocalReads D z q g := by
  intro u mem ok
  apply agree u mem
  intro e
  exact ne (Uniform2752.Reuse.Mask.Addr.leaf.inj (ok.2 _ e)).symm

theorem replayAt (hb : Bank.book ⊆ D) (same : LocalReads D p q g)
    (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p f.header) (e : ℕ) (he : e ≤ 7) :
    f.node q e = f.node g e := by
  refine Fill.node_eq q f g ?_ e he
  intro j _
  unfold Fill.input
  split <;> exact same _ (hb (Bank.included rfl)) (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.allowed tag)

theorem AtSite.chainHeader {r : Fin 2} {s : Fin 256} (site : AtSite f p r s) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p f.header := by
  have h := site.header
  simp only [widen,packed] at h
  unfold _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos
  omega

theorem AtRank.transfer (atI : AtRank q zeros o t i f)
    (hb : Bank.book ⊆ D) (same : LocalReads D p q g) :
    AtRank g zeros o t i f := by
  by_cases h : t.val < 2
  · rw [AtRank,dif_pos h] at atI ⊢
    obtain ⟨site,n,child,each,lft,rgt⟩ := atI
    exact ⟨site,n,child,each,
      lft.trans (replayAt hb same (each false).site.chainHeader 0 (by decide)),
      rgt.trans (replayAt hb same (each true).site.chainHeader 0 (by decide))⟩
  · rw [AtRank,dif_neg h] at atI ⊢
    exact atI

theorem Snapshot.filledAt {r : Snapshot p} (ret : retainedAt sk D q p r)
    (hb : Bank.book ⊆ D) (ops : r.Operands zeros)
    {blocks : ∀ z, Block z} (u : Block.Requests q blocks)
    {pick : (o : Owner p) → (t : Fin 6) → Option (Rank p t)}
    (eq : blocks p = r.block True pick) :
    FilledSlots q zeros (Block.cache q blocks u) := by
  obtain ⟨k,_,real,same⟩ := ret
  intro s hp _
  rcases Block.labels_at q blocks u s hp with nil | ⟨a,b,d,vals⟩
  · exact Or.inl nil
  rw [eq] at vals
  refine Or.inr ⟨a,b,d,(r.block True pick).live a b,r.readFill a b,vals,?_⟩
  intro j hj
  have live : r.present a b j := (Finset.mem_filter.mp hj).2
  exact (r.readRank real.1 real.2.1 ops a b j live).transfer hb same

theorem Block.filled_of_offered (hb : Bank.book ⊆ D) (out : Offered sk q p)
    (pick : PointerChoice p) (ops : ∀ r, retainedAt sk D q p r → r.Operands zeros)
    {blocks : ∀ z, Block z} (u : Block.Requests q blocks)
    (eq : blocks p = physicalBlock sk D q p pick) :
    FilledSlots q zeros (Block.cache q blocks u) := by
  obtain ⟨r,ret,er⟩ := Block.fromOffer (D := D) pick out
  exact Snapshot.filledAt ret hb (ops r ret) u (eq.trans er)

#print axioms readsOff
#print axioms replayAt
#print axioms AtSite.chainHeader
#print axioms AtRank.transfer
#print axioms Snapshot.filledAt
#print axioms Block.filled_of_offered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
