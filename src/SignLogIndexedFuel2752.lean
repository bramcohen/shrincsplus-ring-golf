import SignLogIndexedDriver2752
import SignLogIndexedFailure2752

/-! Indexed physical progress and interpreter fuel for every issuing run.
See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Signer.Scan (Paying)
open SignerLog.Scan (ExitLink Succeeds Both FailureAt')
open Uniform2752
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def reserve (i j : ℕ) := 471*(2^25-i) + 2839000000*(15-j)

theorem reserve_room : 7300652159 + reserve 0 0 ≤ CYCLE_LIMIT := by
  unfold reserve
  decide +kernel

def Progress (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (t : MachineState) : Stage ⊕ Unit → Prop
  | .inr _ => Succeeds SignerLog.image h t 2839000000
  | .inl f => Active (i+1) (j+1) → ∃ u, ExitLink SignerLog.image h t u 2839000000 ∧
      ScanAt entry tree h mark ((p,f)::fs) (i+1) (j+1) u

def PaidProgress (entry tree : MachineState) (h : Hash) (mark : Mark) (V : VisitProgram) : Prop :=
  ∀ fs i j s, ScanAt entry tree h mark fs i j s → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying s t i (answer entry h i) p →
    Progress entry tree h mark fs i j p t
      (evalWithAnswerFn h (V (saltAt entry h i) (answer entry h i) p))

variable {entry tree s t u : MachineState} {h : Hash} {m : Message}
    {mark : Mark} {V : VisitProgram} {n i j : ℕ} {fs : History Place} {p : Place} {f : Stage}

theorem Progress.failure (d : ScanAt entry tree h mark fs i j s)
    (link : ExitLink SignerLog.image h t u 2838999950) (site : FailureAt' u p f)
    (base : u.getReg .x2 = 0x18d0) (ix : u.getMem 0x18d0 = BitVec.ofNat 64 (i+1))
    (paid : (u.getMem 0x18d8).toNat = j+1) (both : Both fs u)
    (carry : Carry entry tree h mark u) : Progress entry tree h mark fs i j p t (.inl f) := by
  intro more
  obtain ⟨v,exit,ready⟩ :=
    failure_exact site base d.live d.order ix paid d.length both carry more
  exact ⟨v,link.trans exit,ready⟩

theorem issue_fuel (loaded : Loop.Loaded entry m) (paid : PaidProgress entry tree h mark V)
    (d : ScanAt entry tree h mark fs i j s) (ok : Issues entry h m mark V n i j fs) :
    Succeeds SignerLog.image h s (reserve i j) := by
  induction n generalizing i j fs s with
  | zero =>
    have act : SignLogCapPotential.Active i j := d.live
    unfold Issues at ok
    rw [SignLogCapPotential.runCap,if_pos act] at ok
    contradiction
  | succ n ih =>
    have tail := ok.next loaded
    have live := d.live
    unfold Active at live
    have edge : Edge entry tree h mark fs i j s (answer entry h i) := d.edge
    rcases edge with ⟨miss,skip⟩|⟨p,t,hit,link,pay⟩
    · rw [miss] at tail
      change Issues entry h m mark V n (i+1) j fs at tail
      obtain ⟨v,run,ready⟩ := skip tail.active
      exact run.success (ih ready tail) (by unfold reserve; omega)
    · have path := paid fs i j s d p t hit pay
      rw [hit] at tail
      dsimp only at tail
      cases ev : evalWithAnswerFn h (V (saltAt entry h i) (answer entry h i) p) with
      | inl f =>
        rw [ev] at tail path
        change Issues entry h m mark V n (i+1) (j+1) ((p,f)::fs) at tail
        obtain ⟨v,run,ready⟩ := path tail.active
        exact (link.trans run).success (ih ready tail) (by unfold reserve; omega)
      | inr b =>
        rw [ev] at path
        change Succeeds SignerLog.image h t 2839000000 at path
        exact link.success path (by unfold reserve; omega)

#print axioms reserve_room
#print axioms Progress.failure
#print axioms issue_fuel
end
end Alias29.U2752.LogCap
