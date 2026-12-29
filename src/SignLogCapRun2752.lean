import SignLogOfferLoop2752
import SignLogCapInduct2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Induction". Runs of the
search as spans that keep the caller's state, and the search assembled
from an abstract capped engine whose runs are such spans. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Environment Stop Again Transfer)
set_option autoImplicit false

variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}

/-- A run of the search: a span whose fuel is its cost, keeping the
caller's state and the pad. -/
def Run (h : Hash) (l : Layer) (s t : MachineState) (b o : Nat) : Prop :=
  Span h l s t b o (b+o) ∧ Transfer s t ∧ pad t = pad s

theorem transfer_trans (a : Transfer s t) (b : Transfer t u) : Transfer s u :=
  ⟨b.base.trans a.base, b.saved.trans a.saved, b.count.trans a.count, a.frame.trans b.frame⟩

theorem Run.trans {b o c d : Nat} (x : Run h l s t b o) (y : Run h l t u c d) :
    Run h l s u (b+c) (o+d) :=
  ⟨(x.1.thenSpan y.1).weaken (Nat.le_refl _) (Nat.le_refl _) (by omega),
    transfer_trans x.2.1 y.2.1, y.2.2.trans x.2.2⟩

open Alias29.U2752.LogCap.Abstract (Engine reach reserve)

/-- The invariant of the assembled search: a root seek whose potentials
fit the budgets. -/
def Budgeted (E : Engine MachineState) (s : MachineState) (b o : Nat) : Prop :=
  E.Seek 1 s ∧ E.Ψ s ≤ b ∧ E.Φ s + E.A + (reserve E (E.height 1) + E.D + E.K + E.M) ≤ o

/-- An abstract engine whose runs are search runs, whose misses and offers
stop, and whose resumes give a root seek with the slot paid, is a search. -/
theorem search_of (E : Engine MachineState)
    (run : ∀ {s t b o}, E.Run s t b o → Run h l s t b o)
    (miss : ∀ t, E.Miss t → Stop p l t ∧ ∀ u, ¬ Again h l t u)
    (offer : ∀ t, E.Offer t → Stop p l t ∧
      ∀ u, Again h l t u → E.Seek 1 u ∧ E.Ψ u ≤ E.Ψ t ∧ E.Φ u + E.A ≤ E.Φ t) :
    Search h p l (Budgeted E) := by
  intro s b o ⟨seek, hb, ho⟩ _
  obtain ⟨t, c, d, r, out⟩ := reach E s seek
  have x := run r
  rcases out with ⟨m, hd, hc⟩ | ⟨f, hd, hc⟩
  · obtain ⟨st, none⟩ := miss t m
    exact ⟨t, c, d, 0, 0, x.1, by omega, by omega, x.2.1, x.2.2, st,
      fun u a => absurd a (none u)⟩
  · obtain ⟨st, next⟩ := offer t f
    refine ⟨t, c, d, E.Ψ t, o - d, x.1, by omega, by omega, x.2.1, x.2.2, st, ?_⟩
    intro u a
    obtain ⟨sk, pb, po⟩ := next u a
    exact ⟨sk, pb, by omega⟩

#print axioms transfer_trans
#print axioms Run.trans
#print axioms search_of

end Alias29.U2752.SignerLog.Scan.Offers
