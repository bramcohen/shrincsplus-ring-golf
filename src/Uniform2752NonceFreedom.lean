import Uniform2752NoncePhysicalFixed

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

variable {sz : Sizes} {K : Type}
structure Column where
  C : Type
  decode : Query → Option C
  Presc : C → Prop

variable {m : ℕ}

def project (f : Fin m → Family sz K) (k : Fin m) : Column :=
  ⟨(f k).C,(f k).decode,(f k).Presc⟩

variable (fams : Fin m → Column)

def chooseCell (q : Query) : Option (Σ k, (fams k).C) :=
  @dite _ (∃ k : Fin m, ∃ c, (fams k).decode q = some c) (Classical.propDecidable _)
    (fun h => some ⟨h.choose, h.choose_spec.choose⟩) (fun _ => none)


def isFree (q : Query) : Prop :=
  ∃ s, chooseCell fams q = some s ∧ ¬ (fams s.1).Presc s.2

variable {f g : Fin m → Family sz K}

theorem N1_eq (same : project f = project g) : N1 f = N1 g := by
  ext q
  rw [mem_N1,mem_N1]
  change isFree (project f) q ↔ isFree (project g) q
  rw [same]


def cells (F : Finset Query) (pr : Query → Prop) : Column where
  C := {q // q ∈ F}
  decode q := @dite _ (q ∈ F) (Classical.propDecidable _)
    (fun h => some ⟨q,h⟩) (fun _ => none)
  Presc c := pr c.val

theorem paintPresc {V : Type} (h : Hash) (M : MData V) :
    (middle h M).Presc = M.Presc := by
  funext r
  apply propext
  constructor
  · rintro ⟨c,mem,ok⟩
    obtain ⟨a,ha,rfl⟩ := preimage h M mem
    exact ⟨a,ha,ok⟩
  · rintro ⟨c,mem,ok⟩
    exact ⟨paint h M r c,List.mem_map.mpr ⟨c,mem,rfl⟩,ok⟩

structure Same {V : Type} (d e : Menu V) : Prop where
  active : d.active = e.active
  examined : d.examined = e.examined
  visits : d.visits = e.visits
  recorded : d.recorded = e.recorded
  keep : d.keep = e.keep
  fixed : d.fixed = e.fixed
  packet : d.chainPacket = e.chainPacket

#print axioms N1_eq
#print axioms paintPresc
end Freedom
end Installed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
