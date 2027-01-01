import Uniform2752NonceFreedom

/-! NonceMenuFreedom2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.U2754.Images
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

namespace Installed
open Uniform2754.Calls.Wire (Ring)
namespace Freedom

variable {V : Type} {d e : Menu V} {S : Loc → BitVec 256} {h g : Hash}

theorem Same.middleDecode (a : Same d e) (h g : Hash) :
    (d.M h).decode = (e.M g).decode := by
  unfold Menu.M
  rw [a.active,a.visits] <;> rfl

theorem Same.middlePresc (a : Same d e) (h g : Hash) :
    (d.M h).Presc = (e.M g).Presc := by
  unfold Menu.M
  rw [paintPresc,paintPresc,a.active,a.visits]

theorem Same.quarterPresc (a : Same d e) (lab : U S h = U S g) :
    (d.Q S h).Presc = (e.Q S g).Presc := by
  funext r
  dsimp only [QData.Presc,Menu.Q]
  rw [a.active,a.examined,lab]

theorem Same.recordedCells (a : Same d e) (S : Loc → BitVec 256) (h g : Hash) :
    (d.R S h).cells = (e.R S g).cells := by
  ext q
  unfold Menu.R
  rw [Physical.mem_recorded,Physical.mem_recorded]
  unfold Physical.recordedCell
  rw [a.middleDecode h g] <;> rfl

theorem Same.upperCells (a : Same d e) (h g : Hash) :
    (d.upper h).cells = (e.upper g).cells := by
  ext q
  unfold Menu.upper
  rw [Physical.mem_upper,Physical.mem_upper,a.keep]

theorem Same.upperPresc (a : Same d e) (h g : Hash) :
    (d.upper h).Presc = (e.upper g).Presc := by
  funext q
  dsimp only [UData.Presc,Menu.upper,Physical.upperData,Menu.rawUpper]
  rw [a.keep,a.fixed,a.packet]

theorem Same.project_eq (a : Same d e) (lab : U S h = U S g) :
    project (d.four S h) = project (e.four S g) := by
  funext k
  fin_cases k
  · change (⟨Ring,(d.Q S h).decode,(d.Q S h).Presc⟩ : Column) =
      ⟨Ring,(e.Q S g).decode,(e.Q S g).Presc⟩
    rw [a.quarterPresc lab] <;> rfl
  · change (⟨Ring,(d.M h).decode,(d.M h).Presc⟩ : Column) =
      ⟨Ring,(e.M g).decode,(e.M g).Presc⟩
    rw [a.middleDecode h g,a.middlePresc h g]
  · change cells (d.R S h).cells d.recorded = cells (e.R S g).cells e.recorded
    rw [a.recordedCells S h g,a.recorded]
  · change cells (d.upper h).cells (d.upper h).Presc =
      cells (e.upper g).cells (e.upper g).Presc
    rw [a.upperCells h g,a.upperPresc h g]

theorem Same.free_eq (a : Same d e) (lab : U S h = U S g) (sk : SecretKey) :
    freeP (d.four S h) (d.layer S h) sk = freeP (e.four S g) (e.layer S g) sk := by
  have deep : Ndeep (d.layer S h) = Ndeep (e.layer S g) := by
    ext q
    rw [mem_Ndeep,mem_Ndeep]
    change FreeDeep (proto (U S h)) q ↔ FreeDeep (proto (U S g)) q
    rw [lab]
  unfold freeP N0
  rw [deep,N1_eq (a.project_eq lab)]

#print axioms Same.middleDecode
#print axioms Same.middlePresc
#print axioms Same.quarterPresc
#print axioms Same.recordedCells
#print axioms Same.upperCells
#print axioms Same.upperPresc
#print axioms Same.project_eq
#print axioms Same.free_eq
end Freedom
end Installed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
