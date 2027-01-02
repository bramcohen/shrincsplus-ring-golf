import Uniform2752NonceReplayVisits

/-! NonceWinnerInstallation2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid FirstTrial)
open Count (Shot Reading)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

namespace ReturnChoice.Source
variable {V : Type} (s : Source V) (D : Finset Query)

def ReachedReplay : Prop :=
  ∀ w v m n y z, s.Reached D w m y → s.Reached D v n z →
    ∀ l : Receipt, l.At s v n (issuedKey v n z) z →
      evalWithAnswerFn w.h (visit w.sk m l.x.r l.x.a (v.place n z)) = Sum.inr ()

def ReachedShots : Prop :=
  ∀ w v m n y z, s.Reached D w m y → s.Reached D v n z →
    ∀ l : Receipt, l.At s v n (issuedKey v n z) z →
      ∀ x u : Paid, FirstTrial x v.sk n v.h s.pair l.x.a (v.place n z) →
        FirstTrial u w.sk m w.h s.pair l.x.a (v.place n z) →
        ∀ L : Reading (v.place n z), Shot x L → ∃ M : Reading (v.place n z), Shot u M

variable {s D}

theorem ReachedShots.replay (tr : s.ReachedShots D) : s.ReachedReplay D := by
  intro w v m n y z left right l pos
  have hit := (ReplayVisits.picks pos)
  have lt := left.fit.2.2.2.1
  have rt := right.fit.2.2.2.1
  obtain ⟨x,fx⟩ := ReplayVisits.makeShot rt hit n
  obtain ⟨u,fu⟩ := ReplayVisits.makeShot lt hit m
  obtain ⟨L,shot⟩ := (ReplayVisits.normalizedShot fx rt hit l.x.r).mpr (ReplayVisits.won pos)
  exact (ReplayVisits.normalizedShot fu lt hit l.x.r).mp
    (tr w v m n y z left right l pos x u fx fu L shot)

theorem ReachedReplay.prefixMask (tr : s.ReachedReplay D) : s.PrefixMask D (s.Wins D) := by
  refine ⟨fun _ h => h,?_⟩
  rintro p ⟨w,m,y,left,i,_,_,_,prior,k,lt,hit⟩ ⟨v,n,z,right,rfl⟩
  obtain ⟨l,pos⟩ := receiptOf right.fit right.out
  exact ReplayVisits.notBlocked (ReplayVisits.picks pos) (tr w v m n y z left right l pos) (prior k lt _ hit)

#print axioms ReachedShots.replay
#print axioms ReachedReplay.prefixMask
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
