import Uniform2752NonceAcrossBucket
import SignLogA5IndexedReturn2752

/-! Entry to the common bucket, and return to seek. See NonceMixedLaunch2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Update bump)
open Stores.Owner.Lazy (source)
open Cache (Slot)
open Attached.Route (height)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (Ordered)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {x : Paid} {oracle : Hash} {h : Height} {s t b d : MachineState}
    {A c : ℕ → ℕ} {L : Finset (Slot h)} {j m k n : ℕ}

theorem IndexedPairFor.acrossRoot {D : MenuRelation} [MenuMoves D]
    {a b' b₀ e w y z : MachineState} {target B : ℕ}
    (pair : IndexedPairFor D h A c L x.p b d s t j m k)
    (f : Front x e w target y z a b₀) (launch : Launch x e w) (start : LocalSeek x.p target b')
    (agree : ∀ Q, Ordered.publicAt x.p Q → oracle Q = x.h Q)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b' s t)
    (src : j = source 1 n) (sup : Supplied h (bump c j 1) s t 1 n)
    (rest : Resting h A (bump c j 1) s t 1)
    (origins : Origins x h A (bump c j 1) L s)
    (left : Control x s) (right : Control x t) (more : Stores.OwnerOffer.count s ≠ 0)
    (empty : ∀ {i o}, Held a b' i o → Sound A (bump c j 1) L i o → ContextFor D h x.p i o →
      Directory A (bump c j 1) i o → Origins x h A (bump c j 1) L i →
      RootExit x h A (bump c j 1) i o → Update s i 1 0 →
      AcrossWithin x oracle a b' i o B) :
    AcrossBudget x oracle a b' s t (B+33+40*slots s+credit s) (B+33+40*slots s+credit t) := by
  have l := pair.left.root src sup.draw sup.step sup.zero left
  have r := pair.right.root src sup.draw sup.other sup.zero' right
  obtain ⟨u,v,walk,enter,off,cut⟩ := rootPair eq sup.draw l r pair.sound pair.context pair.heads
    pair.directory rest pair.twins more oracle
  obtain ⟨xs,q,st,live⟩ := cut.start
  have path := acrossBucket f launch start agree eq room (walk.held held) st live
    (origins.same pair.sound.book.left (unchangedOff off) (copyOff off)) cut.context cut.dir cut.rest
    cut.carry l.ready.row.small sup.draw (by
      intro i o keep ok ctx dir born exit leave
      exact empty keep ok ctx dir born exit (rootTrans enter leave))
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  exact (prependAcross walk path).weaken (by omega) (by omega)

#print axioms IndexedPairFor.acrossRoot
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
