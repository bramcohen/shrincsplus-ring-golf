import Uniform2752NonceReturnPack

/-! Include actual matched trials in the presecret relation and prove packability. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

open _root_.Alias29.Contest.SaltWire (Salt)
open ReaderService (TicketRow)
open TicketRow (Key Table)

namespace ReturnChoice
variable {V : Type} {D : Finset Query}

structure Source (V : Type) where
  menu : Menu V
  seed : Loc → BitVec 256
  hash : Hash
  raw : RawTable
  salt : Message → BitVec 256
  pair : Node × Node

namespace Source
variable (s : Source V)

def Fits (D : Finset Query) (w : Trial Empty) :=
  w.P = point2752 ∧ w.kept = s.menu.active ∧
  TopReplay.CoeffAt w.sk s.raw w.h ∧
  evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some s.pair ∧
  (∀ m, saltQuery w.sk m ∈ D) ∧ (∀ r m, msg r m ∈ D) ∧
  ∃ (g : ReaderGateP size Empty V) (r : Signing),
    Attached (r.menu s.menu s.hash) s.seed s.hash w.sk g ∧
    SaltAt w.sk s.salt g ∧ Keeps g D w.h

def returns (D : Finset Query) : Relation := fun m q z =>
  ∃ w : Trial Empty, s.Fits D w ∧ evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧
    w.kept (w.place m z) ∧ q = issuedKey w m z

theorem packable (D : Finset Query) : Packable (s.returns D) := by
  rintro m q z ⟨w,h,out,_,rfl⟩
  exact issuedPack w h.2.2.2.1 out

theorem fitted {Ω : Type} {N : ℕ} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {r : Signing}
    (x : r.Match s.menu s.hash w B ω i j s.seed)
    (point : w.P = point2752) (salts : r.salt = s.salt)
    (coeff : TopReplay.CoeffAt w.sk s.raw w.h)
    (top : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some s.pair) : s.Fits D w := by
  refine ⟨point,x.active,coeff,top,?_,x.msgMem,B.gate ω i j,r,?_,?_,drawKeeps x.grid⟩
  · rw [x.grid.seed]
    exact x.saltMem
  · rw [x.grid.seed]
    exact x.row
  · rw [x.grid.seed,← salts]
    exact x.saltAt

def install (D : Finset Query) (r : Signing) : Signing :=
  {r with selector := some (ReturnChoice.salt (s.returns D)), rows := ReturnChoice.rows (s.returns D)}

theorem prior {w : Trial Empty} (fit : s.Fits D w)
    (salts : Salts (s.returns D)) (bytes : BytesAgree (s.returns D))
    (r : Signing) (u : ℕ) : (s.install D r).PriorNode w u := by
  change (s.install D r).SelectedAt (ReturnChoice.salt (s.returns D)) w u
  intro m k es rel _ z out kept
  exact record (s.returns D) ⟨salts,bytes,s.packable D⟩ m (issuedKey w m z) z
    ⟨w,fit,out,kept,rfl⟩

#print axioms packable
#print axioms fitted
#print axioms prior
end Source
end ReturnChoice

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
