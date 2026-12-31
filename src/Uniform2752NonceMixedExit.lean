import Uniform2752NonceCheckedObservation
import ReaderPhysicalExit2752

/-! NonceMixedExit2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.SignerLog (image)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (TreeExit exitUnique)
open _root_.Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open _root_.Uniform2752.Reader.Prep.Measure.Owner
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {h : Hash} {s i : MachineState} {n : ℕ}

theorem atOne (path : Prefix image h ownerStop s i n)
    (pc : ∃ l : Height, i.pc = resume l) (one : i.getReg .x10 = 1) :
    At zeroExit h s n := by
  have out : TreeExit i := ⟨pc,.inr one⟩
  obtain ⟨l,eq⟩ := pc
  refine ⟨⟨i,l,path,eq,one⟩,?_⟩
  intro j lt
  constructor
  · rintro ⟨t,k,p,res,bit⟩
    exact (Nat.ne_of_lt lt) (exitUnique path p out ⟨⟨k,res⟩,.inr bit⟩).2.symm
  · rintro t k p ⟨res,bit⟩
    exact (Nat.ne_of_lt lt) (exitUnique path p out ⟨res,.inl bit⟩).2.symm

theorem noHit (path : Prefix image h ownerStop s i n)
    (pc : ∃ l : Height, i.pc = resume l) (zero : i.getReg .x10 = 0) :
    ¬ first zeroExit h s := by
  rintro ⟨j,⟨t,k,p,res,bit⟩,_⟩
  have same := (exitUnique path p ⟨pc,.inl zero⟩ ⟨⟨k,res⟩,.inr bit⟩).1
  subst t
  exact absurd (zero.symm.trans bit) (by decide)

theorem checkedOne {p : P} {U : Prop} {A : Snapshot p → Query → Prop}
    (path : Prefix image h ownerStop s i n)
    (pc : ∃ l : Height, i.pc = resume l) (one : i.getReg .x10 = 1)
    (upper : U) (cov : (endpoint p s i).Covered)
    (valid : ∀ j ≤ n, ∀ q ∈ reads h s j, A (endpoint p s i) q) :
    checked p h s U A = some (endpoint p s i) := by
  have eq := resultAt p (h := h) (n := n) (b := s) (t := i) path
  have ok : Checked p h s U A n := by
    refine ⟨atOne path pc one,upper,?_,?_⟩ <;> rw [eq]
    · exact cov
    · exact valid
  exact (checkedAt ok).trans (congrArg some eq)

#print axioms atOne
#print axioms noHit
#print axioms checkedOne
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
