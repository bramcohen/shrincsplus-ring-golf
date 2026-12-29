import SignLogStageSpan2752
import SignLogJointTail2752

namespace Uniform2752.GiveUp.Phys.LogPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.SignerLog (sub)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Loaded)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index
open Uniform2752.SignRows (Stages)
open Uniform2752.KeyTreeSep (footprint_of_qall)

variable {O Out : Type} {s : MachineState} {D : Finset Query}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {G : ℕ → Digest.Place → Query → Prop} {S : Salt → BitVec 256 → Stages O Out}
  {C : Set D} {R : ℕ → Digest.Place → Set D}

def Zones (s : MachineState) (G : ℕ → Digest.Place → Query → Prop) (C : Set D)
    (R : ℕ → Digest.Place → Set D) : Prop :=
  ∀ j, j ≤ 3 → ∀ p q, G j p q → q ∉ Set.range (message s) ∧
    ∀ hq : q ∈ D, (⟨q,hq⟩ : D) ∈ C ∪ R j p

variable (g : Guarded G S) (compose : ∀ r a p, visit r a p = (S r a).compose p)
    (zone : Zones s G C R)

def reach : RunReach (D := D) s visit where
  base := C
  foot := footPhys C R
  full := fullPhys C R
  outside_fail := by
    intro h r a p st q ev called _ hq
    rw [compose] at ev called
    obtain ⟨j,hj,hi,gq⟩ := (g.span r a p h).2 q called
    rw [ev] at hj
    rcases (zone j hi p q gq).2 hq with hc | hr
    · exact Or.inl hc
    · exact Or.inr ⟨j,hj,hi,hr⟩
  outside_full := by
    intro h r a p q called _ hq
    rw [compose] at called
    obtain ⟨j,_,hi,gq⟩ := (g.span r a p h).2 q called
    rcases (zone j hi p q gq).2 hq with hc | hr
    · exact Or.inl hc
    · exact Or.inr ⟨j,hi,hr⟩

include g compose zone in
theorem visit_reads (mark : Digest.Mark) (h : Hash) :
    Loop.VisitReads (jobPhys mark visit) s (2^25) h := by
  have safe : ∀ r a p, ∀ q ∈ footprint (liftM (visit r a p) : OracleComp World _),
      q ∉ Set.range (message s) := by
    intro r a p
    rw [compose]
    exact footprint_of_qall _ _ (g.all r a p (A := fun q => q ∉ Set.range (message s))
      (fun j hj q hq => (zone j hj p q hq).1))
  intro n _ a p q hq hm
  exact False.elim (safe (Loop.nonce (start (h (seed s))) (2^25) n) a p q hq hm)

#print axioms reach
#print axioms visit_reads
end
end Uniform2752.GiveUp.Phys.LogPrefix
