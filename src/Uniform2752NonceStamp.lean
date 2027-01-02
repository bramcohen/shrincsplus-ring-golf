import Uniform2752NonceOrdinal
import Uniform2752NoncePayments

/-! Decode one marked place from a sign ordinal and a payment slot. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)

abbrev Serial := Fin (2^40) × Fin 15

def sessionAt (i : ℕ) := (real programs w.sk w.h w.p w.tree i).1

def signingAt (i : ℕ) (m : Message) : Prop :=
  ∃ k es, sessionAt w i = (Raw.sign m k,es)

theorem signingAtReal {i : ℕ} {m : Message} (atI : signingAt w i m) : realSign w i := by
  obtain ⟨k,es,e⟩ := atI
  exact ⟨m,k,es,(real programs w.sk w.h w.p w.tree i).2,Prod.ext e rfl⟩

def Stamp (key : Serial) (p : P) : Prop :=
  ∃ i m, signingAt w i m ∧ realOrdinal w i = key.1.val ∧
    (signPayments w.sk m w.h)[key.2.val]? = some p

theorem stampUnique {key : Serial} {p q : P} (left : Stamp w key p) (right : Stamp w key q) :
    p = q := by
  obtain ⟨i,m,a,oi,slot⟩ := left
  obtain ⟨j,n,b,oj,slot'⟩ := right
  have same : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim ((signBefore w lt (signingAtReal w a)).ne (oi.trans oj.symm))
    · exact eq
    · exact False.elim ((signBefore w gt (signingAtReal w b)).ne (oj.trans oi.symm))
  subst j
  obtain ⟨k,es,s⟩ := a
  obtain ⟨l,fs,t⟩ := b
  have msg : m = n := (Raw.sign.inj (Prod.mk.inj (s.symm.trans t)).1).1
  subst n
  exact Option.some.inj (slot.symm.trans slot')

def atStamp (place : M → P) (key : Serial) : Option M :=
  if h : ∃ p, Stamp w key (place p) then some h.choose else none

theorem atStamp_eq {place : M → P} (inj : Function.Injective place) {key : Serial}
    {p : M} (hit : Stamp w key (place p)) : atStamp w place key = some p := by
  have h : ∃ a, Stamp w key (place a) := ⟨p,hit⟩
  rw [atStamp,dif_pos h]
  exact congrArg some (inj (stampUnique w h.choose_spec hit))

#print axioms signingAtReal
#print axioms stampUnique
#print axioms atStamp_eq
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
