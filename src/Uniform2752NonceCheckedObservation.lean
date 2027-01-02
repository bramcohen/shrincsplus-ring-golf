import Uniform2752NonceEndpointControl
import ReaderMeasureReturn2752
import ReaderMeasureProcedure2752

/-! Success with exclusion of earlier hits and zero returns. See NonceCheckedObservation2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open _root_.Uniform2752.Reader.Prep.Measure (same_reads)
open _root_.Uniform2752.Reader.Prep.Measure.Owner
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def zeroExit (s : MachineState) (_ : ℕ) :=
  (∃ l : Height, s.pc = resume l) ∧ s.getReg .x10 = 0

def result (p : P) (h : Hash) (b : MachineState) (n : ℕ) :=
  endpoint p b (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.observe (sub.image .sign) h cut n b).1

def Checked (p : P) (h : Hash) (b : MachineState)
    (upper : Prop) (allowed : Snapshot p → Query → Prop) (n : ℕ) : Prop :=
  At zeroExit h b n ∧ upper ∧ (result p h b n).Covered ∧
    ∀ j ≤ n, ∀ q ∈ reads h b j, allowed (result p h b n) q

def checked (p : P) (h : Hash) (b : MachineState)
    (upper : Prop) (allowed : Snapshot p → Query → Prop) : Option (Snapshot p) :=
  if e : ∃ n, Checked p h b upper allowed n then some (result p h b e.choose)
  else none

variable {p : P} {h g : Hash} {b t : MachineState} {n j : ℕ}
    {U V : Prop} {A B : Snapshot p → Query → Prop} {r : Snapshot p}

theorem hitUnique (x : At zeroExit h b n) (y : At zeroExit h b j) : n = j := by
  rcases lt_trichotomy n j with lt|eq|gt
  · exact ((y.2 n lt).1 x.1).elim
  · exact eq
  · exact ((x.2 j gt).1 y.1).elim

theorem resultAt (p : P) (path : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix (sub.image .sign) h cut b t n) :
    result p h b n = endpoint p b t := by
  unfold result
  rw [exact_prefix.mp path] <;> rfl

theorem checkedAt (x : Checked p h b U A n) :
    checked p h b U A = some (result p h b n) := by
  have e : ∃ k, Checked p h b U A k := ⟨n,x⟩
  rw [checked,dif_pos e,hitUnique e.choose_spec.1 x.1]

theorem checkedSome (ok : checked p h b U A = some r) :
    ∃ i, Checked p h b U A i ∧ result p h b i = r := by
  unfold checked at ok
  split at ok
  next e => exact ⟨e.choose,e.choose_spec,Option.some.inj ok⟩
  next => contradiction

theorem checkedNone (off : ¬ first zeroExit h b ∨ ¬ U) :
    checked p h b U A = none := by
  unfold checked
  apply dif_neg
  rintro ⟨i,atI,upper,_⟩
  exact off.elim (fun no => no ⟨i,atI⟩) (fun no => no upper)

theorem checkedReplay (ok : checked p h b U A = some r) (upper : V)
    (agree : ∀ q, A r q → h q = g q ∧ B r q) : checked p g b V B = some r := by
  obtain ⟨i,⟨atI,_,cov,valid⟩,eq⟩ := checkedSome ok
  subst r
  have keep : ∀ j ≤ i, ∀ q ∈ reads h b j, h q = g q :=
    fun j le q mem => (agree q (valid j le q mem)).1
  have next := (at_iff zeroExit keep).mp atI
  obtain ⟨t,l,path,_⟩ := atI.1
  have endEq : result p g b i = result p h b i :=
    (resultAt p ((prefix_iff (keep i le_rfl)).mp path)).trans (resultAt p path).symm
  have right : Checked p g b V B i := by
    refine ⟨next,upper,endEq.symm ▸ cov,?_⟩
    intro j le q mem
    have trace : reads h b j = reads g b j := same_reads _ (keep j le)
    rw [← trace] at mem
    rw [endEq]
    exact (agree q (valid j le q mem)).2
  exact (checkedAt right).trans (congrArg some endEq)

#print axioms hitUnique
#print axioms resultAt
#print axioms checkedAt
#print axioms checkedSome
#print axioms checkedNone
#print axioms checkedReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
