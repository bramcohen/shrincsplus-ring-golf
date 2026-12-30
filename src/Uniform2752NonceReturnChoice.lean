import Uniform2752NonceTopPopulation

/-! Choose the salt and packed row from compatible returns before the column draw. See NonceCount2752.md. -/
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

open _root_.Alias29.Contest (SaltWire.Salt)
open ReaderService (TicketRow)
open TicketRow (Key Table)

namespace ReturnChoice

abbrev Relation := Message → Key → Signature size → Prop

variable (L : Relation)
def Salts := ∀ m q z q' z', L m q z → L m q' z' → q.1 = q'.1
def BytesAgree := ∀ m m' q z z', L m q z → L m' q z' → z = z'
def Packable := ∀ m q z, L m q z → ∃ row : TicketRow, row.pack q = some z

def consistent := Salts L ∧ BytesAgree L ∧ Packable L

def records (f : Message → Salt) (rows : Table) :=
  ∀ m q z, L m q z → f m = q.1 ∧ (rows q).bind (fun row => row.pack q) = some z

def salt (m : Message) : Salt :=
  if h : ∃ s, ∃ q z, L m q z ∧ s = q.1 then h.choose else 0

def localRow (q : Key) (row : TicketRow) := ∃ m z, L m q z ∧ row.pack q = some z

def rows (q : Key) : Option TicketRow :=
  if h : ∃ row, localRow L q row then some h.choose else none

theorem record (ok : consistent L) : records L (salt L) (rows L) := by
  intro m q z ret
  obtain ⟨same,bytes,pack⟩ := ok
  constructor
  · have h : ∃ s, ∃ v y, L m v y ∧ s = v.1 := ⟨q.1,q,z,ret,rfl⟩
    rw [salt,dif_pos h]
    obtain ⟨v,y,other,eq⟩ := h.choose_spec
    exact eq.trans (same m v y q z other ret)
  · obtain ⟨row,hit⟩ := pack m q z ret
    have h : ∃ a, localRow L q a := ⟨row,m,z,ret,hit⟩
    rw [rows,dif_pos h]
    obtain ⟨n,y,other,eq⟩ := h.choose_spec
    exact eq.trans (congrArg some (bytes n m q y z other ret))

theorem necessary {f : Message → Salt} {tab : Table} (ok : records L f tab) :
    consistent L := by
  refine ⟨fun m q z v y a b => (ok m q z a).1.symm.trans (ok m v y b).1,?_,?_⟩
  · intro m n q z y a b
    exact Option.some.inj ((ok m q z a).2.symm.trans (ok n q y b).2)
  · intro m q z a
    have hit := (ok m q z a).2
    cases e : tab q with
    | none => rw [e] at hit; cases hit
    | some row => rw [e] at hit; exact ⟨row,hit⟩

#print axioms record
#print axioms necessary
end ReturnChoice

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
