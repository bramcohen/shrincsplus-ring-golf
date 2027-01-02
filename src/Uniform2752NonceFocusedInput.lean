import Uniform2752NonceDependencies
import Uniform2752NonceInactiveVector
import Uniform2752CoupledDisj

/-! Full answers at the normalized owner input. See NonceCheckedObservation2752. -/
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
def canonical (p : P) : Zeros p := fun _ => (0,0)
def lowAt (p : P) (q : Query) :=
  ∃ r : Ring, r.p = widen (packed p) ∧ (r.row = 0 ∨ r.degree.val < 7) ∧ q = ringQuery r

def focused (p : P) (z : Zeros p) (h : Hash) : Hash := fun q =>
  if e : ∃ j, ringQuery (packets p (canonical p) j) = q then
    h (ringQuery (packets p z e.choose))
  else if publicAt p q ∨ lowAt p q then h q else 0

theorem focusedQuarter (z : Zeros p) (h : Hash) (j : Nonces p) :
    focused p z h (ringQuery (packets p (canonical p) j)) = h (ringQuery (packets p z j)) := by
  have e : ∃ i, ringQuery (packets p (canonical p) i) =
      ringQuery (packets p (canonical p) j) := ⟨j,rfl⟩
  have eq : e.choose = j := (packets p (canonical p)).injective (Physical.ring_inj e.choose_spec)
  rw [focused,dif_pos e,eq]

theorem focusedSame (z : Zeros p) (h : Hash) {q : Query} (yes : publicAt p q ∨ lowAt p q) :
    focused p z h q = h q := by
  have no : ¬ ∃ i, ringQuery (packets p (canonical p) i) = q := by
    rintro ⟨i,rfl⟩
    let r := packets p (canonical p) i
    rcases yes with pub | ⟨v,_,low,eq⟩
    · have tag := pub.1.2.1
      change (ringQuery r).2.toNat % 256 = 4 ∨ (ringQuery r).2.toNat % 256 = 0 at tag
      simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound,ring_low] at tag
      omega
    · have e : r = v := Physical.ring_inj eq
      subst v
      have qr := valid_packet p (canonical p) i
      rcases low with row|degree
      · exact (show (0 : Fin 2) ≠ 1 by decide) (row.symm.trans qr.2.1)
      · exact degree.ne qr.2.2
  rw [focused,dif_neg no,if_pos yes]

theorem focusedVector (z : Zeros p) (h : Hash) :
    vectorAt p (canonical p) (focused p z h) = vectorAt p z h := by
  have same : LeafStable p (fun r => focused p z h (ringQuery r)) (fun r => h (ringQuery r)) :=
    fun r pos low => focusedSame z h (.inr ⟨r,pos,low,rfl⟩)
  have tuple : (fun i => focused p z h (ringQuery (packets p (canonical p) i))) =
      (fun i => h (ringQuery (packets p z i))) := funext (focusedQuarter z h)
  rw [vectorAt,vectorAt,leafLabels same,tuple]

include a keep hb off in
theorem inactiveFocused (fixed : DirectGate.Fixed d) (record : RecordsLeaf d p) :
    focused p (physicalZeros sk H p) H = focused p (ordinaryZeros S h p) h := by
  have z : physicalZeros sk H p = ordinaryZeros S h p := by
    rw [actualZeros a keep hb p,Physical.siteZeros,a.quarter] <;> rfl
  rw [z]
  funext q
  unfold focused
  split
  · exact inactiveQuarter a keep hb off _
  · split
    next yes =>
      rcases yes with pub | ⟨r,pos,low,rfl⟩
      · exact DirectGate.read a keep hb fixed pub.1
      · exact readRecorded a keep hb r (inRecord off S h r pos low) (record r pos low)
    next => rfl

#print axioms focusedQuarter
#print axioms focusedSame
#print axioms focusedVector
#print axioms inactiveFocused
end Count.Ordered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
