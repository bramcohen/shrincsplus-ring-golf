import Uniform2752NonceOverlayRoot

/-! NonceOverlayCache2752. -/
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
open Installed
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}


open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)
variable {p : P} (a : Attached d S h sk G) (keep : Keeps G D H)
    (hb : Bank.book ⊆ D) (off : ¬ d.active p)

namespace Count.Ordered
open RiscvZkvm.Rv64


variable {g : Hash} (pass : ∀ q, H q = h q → g q = h q)

include pass in
theorem passFocused (p : P) (z : Zeros p) (q : Query)
    (same : focused p z H q = focused p z h q) : focused p z g q = focused p z h q := by
  unfold focused at same ⊢
  split_ifs at same ⊢ <;> first | rfl | exact pass _ same

include a keep hb pass in
theorem passZeros (p : P) : ordinaryZeros S g p = ordinaryZeros S h p := by
  have cover (c : DCell) : deepQuery c ∈ D := hb (Bank.included rfl)
  have eq := labels_eq S h g (fun l ok ns => (pass _ (readDeep a keep cover l ok ns)).symm)
  unfold ordinaryZeros
  rw [eq]

include a keep hb pass in
theorem passExamined {o : Owner p} {t : Fin 6} {i : Rank p t}
    (seen : ExaminedRank d S h p o t i) (k : Fin 8) :
    vectorAt p (ordinaryZeros S g p) g o t k i =
      vectorAt p (ordinaryZeros S h p) h o t k i := by
  rw [passZeros a keep hb pass p]
  exact visitedRank (p := p) (H := fun r => h (ringQuery r))
    (G := fun r => g (ringQuery r)) (visit := MiddleVisit d h)
    (v := fun j => h (ringQuery (packets p (ordinaryZeros S h p) j)))
    (u := fun j => g (ringQuery (packets p (ordinaryZeros S h p) j)))
    (exam := fun j => d.examined (packets p (ordinaryZeros S h p) j))
    (fun r v => pass _ (readMiddle a keep hb r v))
    (fun j v => pass _ (readExamined a keep hb j v)) seen k

include a keep hb off pass in
theorem passInactive (fixed : DirectGate.Fixed d) (record : RecordsLeaf d p) :
    focused p (ordinaryZeros S g p) g = focused p (ordinaryZeros S h p) h ∧
    vectorAt p (ordinaryZeros S g p) g = vectorAt p (ordinaryZeros S h p) h := by
  have z : physicalZeros sk H p = ordinaryZeros S h p := by
    rw [actualZeros a keep hb p,Physical.siteZeros,a.quarter] <;> rfl
  have old := inactiveFocused a keep hb off fixed record
  rw [z] at old
  rw [passZeros a keep hb pass p]
  have eq := funext fun q => passFocused pass p (ordinaryZeros S h p) q (congrFun old q)
  refine ⟨eq,?_⟩
  rw [← focusedVector,← focusedVector (ordinaryZeros S h p) h,eq]

#print axioms passFocused
#print axioms passZeros
#print axioms passExamined
#print axioms passInactive
end Count.Ordered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
