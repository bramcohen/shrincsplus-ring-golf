import ReaderFieldsVisit2752
import SignLogTargetDomain2752

/-! The owner trace and salt exception in R9aFields2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest.SaltWire (seed block)
open Alias29.U2752.Signer.Scan
open PathWire (profile)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem seed_permitted (s : MachineState) (p : Place) :
    permitted (.leaf p) (seed s) := by
  constructor
  · simp only [seed,block,query_word 1 (by decide) _ (show 0 < 8*1 by decide)]
    decide
  · intro b hb
    rw [seed_row] at hb
    cases hb

variable {x : Paid} {s t v w a b z : MachineState} {y n : ℕ}

theorem TracedSearch.lowRun
    (f : TracedSearch x.h x.p x.a x.r z ((ownerStart v x.r x.a x.p y).setPC 0x69cc) a b)
    (init : nextBank .ht0 v) (k : Held a b s t) (second : ChosenOffer x t w)
    (tail : good x.h ownerStop (.leaf x.p) b w n) :
    ∃ qs, LowRun x.h (profile x.p) ((ownerStart v x.r x.a x.p y).setPC 0x69cc) s qs ∧
      ∀ q ∈ qs, permitted (.leaf x.p) q := by
  obtain ⟨_,first,_⟩ := f.trace
  obtain ⟨path,qs,tr,allowed⟩ := goodTrans _ _ _ _ _ _ _ _ first tail
  obtain ⟨fixed,offer⟩ := f.modelOffer init k second
  exact ⟨qs,⟨⟨t,w,_,_,_,path,tr,offer,fixed⟩⟩,fun q mem => (allowed q mem).1⟩

theorem Front.lowRun {d u r : MachineState} (f : Front x d r y u z a b)
    (init : nextBank .ht0 x.v) (k : Held a b s t) (second : ChosenOffer x t w)
    (tail : good x.h ownerStop (.leaf x.p) b w n) :
    ∃ qs, LowRun x.h (profile x.p) ((model x y).setPC 0x69cc) s qs ∧
      ∀ q ∈ qs, permitted (.leaf x.p) q := by
  obtain ⟨_,first,_⟩ := f.permittedRun
  obtain ⟨path,qs,tr,allowed⟩ := goodTrans _ _ _ _ _ _ _ _ first tail
  obtain ⟨fixed,offer⟩ := f.modelOffer init k second
  exact ⟨qs,⟨⟨t,w,_,_,_,path,tr,offer,fixed⟩⟩,fun q mem => (allowed q mem).1⟩

theorem common_except_seed {h g : Hash} {qs rs : List Query} {p : Place}
    (allowed : ∀ q ∈ qs, permitted (.leaf p) q) (exception : Query → Prop)
    (fixed : ∀ q : Query, unpackWord q.2 0 ≠ 3 → ¬ exception q → h q = g q)
    (apart : ∀ q ∈ qs, q ∈ rs → ¬ exception q) :
    ∀ q ∈ qs, q ∈ rs → h q = g q :=
  fun q l r => fixed q (allowed q l).1 (apart q l r)

#print axioms seed_permitted
#print axioms TracedSearch.lowRun
#print axioms Front.lowRun
#print axioms common_except_seed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
