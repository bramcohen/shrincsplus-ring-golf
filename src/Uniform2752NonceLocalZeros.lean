import Uniform2752NonceDeepAllowed
import Uniform2752NonceBlockRanks

/-! Transfer witness operands and all live ranks to the trial hash. See NonceCount2752.md. -/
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

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (permitted Packets)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Chain)
open Installed (U form proto operands reply unfoldU sampled seedCell)
variable {p : P} {D : Finset Query} {g q : Hash} {sk : SecretKey}

theorem localLabels (hb : Bank.book ⊆ D) (same : LocalReads D p g q) (sk : SecretKey)
    (l : Loc) : l.1 = widen (packed p) →
      U (sampled sk g) g l = U (sampled sk q) q l := by
  refine (measure Installed.height).wf.induction l ?_
  intro l ih pos
  have eq : operands (U (sampled sk g) g) l = operands (U (sampled sk q) q) l :=
    localOperands (fun k lt e => ih k lt (e.trans pos))
  have step : reply (sampled sk g) g (U (sampled sk g) g) l =
      reply (sampled sk q) q (U (sampled sk q) q) l := by
    unfold reply Installed.packet
    rw [eq]
    split_ifs
    · exact deepSame hb same l pos (seedCell sk l).2
    · rfl
    · exact deepSame hb same l pos _
  rw [unfoldU (sampled sk g),unfoldU (sampled sk q) q l,step]

theorem localZeros (hb : Bank.book ⊆ D) (same : LocalReads D p g q) (sk : SecretKey) :
    physicalZeros sk g p = physicalZeros sk q p := by
  funext c
  let pair := Installed.locator (widen (packed p)) (siteIndex p c)
  exact Prod.ext (localLabels hb same sk pair.1 rfl) (localLabels hb same sk pair.2 rfl)

theorem Snapshot.retainedOperands (r : Snapshot p) (hb : Bank.book ⊆ D)
    (ret : retainedAt sk D q p r) : r.Operands (physicalZeros sk q p) := by
  obtain ⟨g,_,real,same⟩ := ret
  rw [← localZeros hb (show LocalReads D p g q from same) sk]
  exact r.realOperands real

theorem livePhysical (hb : Bank.book ⊆ D) (pick : PointerChoice p)
    (ok : (physicalBlock sk D q p pick).success) :
    Block.PhysicalRanks q (physicalZeros sk q p) (physicalBlock sk D q p pick) := by
  unfold physicalBlock Block.ofRetained at ok ⊢
  split at ok
  next e =>
    rw [dif_pos e]
    obtain ⟨g,_,real,same⟩ := e.choose_spec
    have ops := e.choose.retainedOperands hb e.choose_spec
    intro o t i live
    have on : e.choose.present o t i := (Finset.mem_filter.mp live).2
    exact (e.choose.readRank real.1 real.2.1 ops o t i on).transfer hb same
  next => exact False.elim ok

#print axioms localLabels
#print axioms localZeros
#print axioms Snapshot.retainedOperands
#print axioms livePhysical

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
