import ReaderPhysicalHit2752
import Uniform2752NonceCellRow

/-! ReaderPhysicalHit2752.md. Keep the local observation fixed across choices of scan prefix. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM (Away)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (permitted)
open _root_.Alias29.U2752.Signer.MenuChain (zero)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

abbrev PointerChoice (p : P) :=
  Snapshot p → (o : Owner p) → (t : Fin 6) → Option (Rank p t)

def retainedAt (sk : SecretKey) (D : Finset Query) (q : Hash) (p : P)
    (r : Snapshot p) : Prop :=
  ∃ g : Hash, Offered sk g p ∧ r.Realized sk g ∧
    ∀ u ∈ D, permitted (.leaf p) u → g u = q u

def Block.ofRetained {p : P} (pick : PointerChoice p) (keep : Snapshot p → Prop) : Block p :=
  if h : ∃ r, keep r then h.choose.block True (pick h.choose)
  else ⟨False,fun _ _ => ∅,fun _ _ _ => ⟨0,0,0,zero,zero⟩,fun _ _ => none⟩

def physicalBlock (sk : SecretKey) (D : Finset Query) (q : Hash) (p : P)
    (pick : PointerChoice p) : Block p :=
  Block.ofRetained pick (retainedAt sk D q p)

variable {sk : SecretKey} {D : Finset Query} {q g : Hash} {p z : P}

theorem Block.fromOffer (pick : PointerChoice p) (out : Offered sk q p) :
    ∃ r : Snapshot p, retainedAt sk D q p r ∧
      physicalBlock sk D q p pick = r.block True (pick r) := by
  obtain ⟨r,real⟩ := snapshotOfOffer out
  have e : ∃ s, retainedAt sk D q p s := ⟨r,q,out,real,fun _ _ _ => rfl⟩
  exact ⟨e.choose,e.choose_spec,by rw [physicalBlock,Block.ofRetained,dif_pos e]⟩

theorem Block.success_of_offered (pick : PointerChoice p) (out : Offered sk q p) :
    (physicalBlock sk D q p pick).success := by
  obtain ⟨r,_,eq⟩ := Block.fromOffer (D := D) pick out
  rw [eq]
  exact True.intro

theorem retainedAt_off (ne : z ≠ p)
    (agree : ∀ u ∈ D, Away p u → q u = g u) :
    retainedAt sk D q z = retainedAt sk D g z := by
  have localEq (u : Query) (mem : u ∈ D) (ok : permitted (.leaf z) u) : q u = g u := by
    apply agree u mem
    intro e
    exact ne (Uniform2752.Reuse.Mask.Addr.leaf.inj (ok.2 _ e)).symm
  funext r
  apply propext
  constructor
  · rintro ⟨k,off,real,same⟩
    exact ⟨k,off,real,fun u mem ok => (same u mem ok).trans (localEq u mem ok)⟩
  · rintro ⟨k,off,real,same⟩
    exact ⟨k,off,real,fun u mem ok => (same u mem ok).trans (localEq u mem ok).symm⟩

theorem physicalBlock_off (pick : PointerChoice z) (ne : z ≠ p)
    (agree : ∀ u ∈ D, Away p u → q u = g u) :
    physicalBlock sk D q z pick = physicalBlock sk D g z pick := by
  unfold physicalBlock
  rw [retainedAt_off ne agree]

#print axioms Block.fromOffer
#print axioms Block.success_of_offered
#print axioms retainedAt_off
#print axioms physicalBlock_off
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
