import SignHeadPaid

/-! Keep the count and payload projections and the HT3 cache together
through every skipped salt, including the last possible admission. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Uniform2752.Visit.HT3 (OpenScan)
open Alias29.U2752.Top (Top2752)
open HT3.Opening (High projected)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree old s : MachineState} {h : Hash} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {n b r : Nat} {st : St}

namespace SavedScan

def answer (entry : MachineState) (h : Hash) (n : Nat) :=
  h (SaltWire.index entry h (2^25 - (n+1)))

def queries (entry : MachineState) (h : Hash) (n : Nat) : Nat → List Query
  | 0 => [SaltWire.index entry h (2^25 - (n+1))]
  | r+1 => SaltWire.index entry h (2^25 - (n+(r+1)+1)) :: queries entry h n r

def FirstPaid (entry tree : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n b : Nat) (fs : Loop.History Place) (p : Place) (s : MachineState) :=
  ∃ old tape, SavedScan entry tree old S t h (n+1) (b+1) (fs,tape) ∧
    Paying old s (2^25 - (n+1)) (answer entry h n) p

private def watch (entry tree : MachineState) (S : OpenScan) (t : Top2752 S.toScan) :
    Projection := fun m =>
  memory entry (TopTokens.mark (S.pair t.out)) m ∧
  HT3.Opening.projection tree (S.pair t.out) m ∧
  ∀ x : {p : Word // Outside p}, 0x58000 ≤ x.val.toNat → m x = tree.getMem x.val

private theorem step (r : SavedScan entry tree old S t h (n+1) (b+1) st) :
    TFixed image h (Scanned entry h (TopTokens.mark (S.pair t.out))
      (withMemory entry h (watch entry tree S t)) n b st old)
      old [SaltWire.index entry h (2^25 - (n+1))] 1 248 := by
  have l := r.live
  have full : Live entry h (TopTokens.mark (S.pair t.out))
      (withMemory entry h (watch entry tree S t)) (n+1) (b+1) st old :=
    ⟨l.fuel,l.slot,l.paid,l.length,l.tape,l.ready,l.target,l.tables.1,l.tables.2,
      projected.mpr r.cache,fun x hx => r.frame _ hx⟩
  exact full.tscan (records_withMemory _ _ _)

theorem admitted (scan : SavedScan entry tree old S t h (n+r+1) (b+1) st)
    (skip : ∀ i, n < i → i ≤ n+r →
      Digest.select (TopTokens.mark (S.pair t.out)) st.1 (answer entry h i) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) st.1 (answer entry h n) = some p) :
    TFixed image h (FirstPaid entry tree S t h n b st.1 p)
      old (queries entry h n r) (r+1) (248*(r+1)) := by
  induction r generalizing st old with
  | zero =>
    rw [queries, Nat.mul_one]
    have path := scan.step
    rw [← List.append_nil [SaltWire.index entry h (2^25 - (n+1))]]
    refine path.bind (b' := 0) (o' := 0) ?_
    intro s out
    unfold Scanned at out
    dsimp only at out
    unfold answer at hit
    rw [hit] at out
    exact .next ⟨old,st.2,scan,out⟩
  | succ r ih =>
    rw [queries, show r+1+1 = 1+(r+1) by omega, show 248*(1+(r+1)) = 248+248*(r+1) by omega]
    refine scan.step.bind (tr' := queries entry h n r) (b' := r+1) (o' := 248*(r+1)) ?_
    intro s out
    have miss := skip (n+(r+1)) (by omega) le_rfl
    unfold answer at miss
    unfold Scanned at out
    dsimp only at out
    rw [miss] at out
    dsimp only at out
    rw [if_neg (by omega)] at out
    have high : High tree s := by
      intro x lo
      have away : Outside x := by
        refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd lo (by decide)
      exact out.tables.2.2.2 ⟨x,away⟩ lo
    exact ih (st := (st.1,Function.update st.2 (Refresh.pos (2^25) (n+(r+1)))
        (answer entry h (n+(r+1))))) ⟨scan.roots,projected.mp out.tables.2.2.1,high,
      out.project (fun _ x => x.1),scan.choice⟩ (fun i lo hi => skip i lo (by omega)) hit

#print axioms admitted
end SavedScan
end Alias29.U2752.Signer.Scan.VisitData
