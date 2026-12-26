import SignGateRoute
import SignGateTape

/-! The actual image keeps PAID in memory. Account for unmarked
skips through the counter test using that layout and the candidate's
paid loop. A marked answer may still be blocked by the history. -/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Mark Place pick)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 650000
attribute [local irreducible] SaltWire.index SaltWire.hide

/-- A caller can relate the persistent tables to the history. The
salt words and temporary answer buffer are scratch on each scan. -/
abbrev Invariant := Loop.History Place → ({p : Word // Outside p} → Word) → Prop

structure Live (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (st : St) (s : MachineState) : Prop where
  fuel : 0 < n ∧ n ≤ 2^25
  slot : 0 < k
  paid : (s.getMem 0x18d8).toNat + k = 26
  length : st.1.length + k = 26
  tape : ∀ j : Fin (2^25), j.val < 2^25 - n → st.2 j = h (SaltWire.index entry h j.val)
  ready : Ready entry h (2^25 - n) s
  target : TargetReady s mark
  tables : inv st.1 (fun p => s.getMem p.val)

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k : Nat} {st : St}

/-- Store the current answer in the paid tape without changing the
failed history. The machine leaves PAID unchanged and advances x25. -/
theorem Live.more (l : Live entry h mark inv (n+1) (k+1) st s) (hn : 0 < n)
    (f : Frame s t) :
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index entry h i)
    Live entry h mark inv n (k+1)
      (st.1, Function.update st.2 (Refresh.pos (2^25) n) a) (advance t i) := by
  intro i a
  have upper := l.fuel.2
  have eq : 2^25 - n = i+1 := by unfold i; omega
  refine ⟨⟨hn, by omega⟩,l.slot,?_,l.length,?_,?_,f.advance_ready l.target _,?_⟩
  · change (t.getMem 0x18d8).toNat + (k+1) = 26
    rw [f.mem _ (by unfold Outside; decide)]
    exact l.paid
  · intro j hj
    change Function.update st.2 (Refresh.pos (2^25) n) a j = _
    by_cases same : j = Refresh.pos (2^25) n
    · rw [same, Function.update_self]
      rfl
    · rw [Function.update_of_ne same]
      have ne : j.val ≠ i := fun e => same (Fin.ext e)
      exact l.tape j (by omega)
  · rw [eq]
    exact l.ready.again (by omega) f
  · have same : (fun p : {p : Word // Outside p} => (advance t i).getMem p.val) =
        (fun p => s.getMem p.val) := funext fun p => f.mem _ p.property
    rw [same]
    exact l.tables

def after (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (d : Decision St) (t : MachineState) : Prop :=
  match d with
  | .issue => False
  | .skip x => Live entry h mark inv n (k+1) x t
  | .retry x => Live entry h mark inv n k x t

variable {Out : Type} {m : Message} {T : Tariff}
  {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- Local work remaining after the jump to 0x1378. This includes
history rejection, every paid visit, packing, retries and their exits.
One block has already paid for the digest. -/
def Marked (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (p : PaidLoop St (BitVec 256)) : Prop :=
  ∀ n k st s, Live entry h mark inv (n+1) (k+1) st s →
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    ∀ place, pick mark a = some place → 1 ≤ p.charge n k st a ∧
    ∀ t : MachineState, t.pc = 0x1378 →
    Frame s t → (∀ p, t.getMem p = (reply s a).getMem p) →
    Piece image h (after entry h mark inv n k (p.visit n k st a)) t (p.charge n k st a - 1)

theorem Live.step (l : Live entry h mark inv (n+1) (k+1) st s) (loaded : Loop.Loaded entry m)
    (fee : T.skip = 1)
    (rest : Marked entry h mark inv (bridge2 T mark visit m entry (SaltWire.hide entry h))) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let p := bridge2 T mark visit m entry (SaltWire.hide entry h)
    Piece image h (after entry h mark inv n k (p.visit n k st a)) s (p.charge n k st a) := by
  intro a p
  let i := 2^25 - (n+1)
  have upper := l.fuel.2
  have live : i < 2^25 := by unfold i; omega
  have start : Piece image h (fun t => t.pc = DigestGate.nextPC 0x1358 mark a ∧
      Frame s t ∧ ∀ b, t.getMem b = (reply s a).getMem b) s 1 := ⟨_,l.ready.segment l.target⟩
  cases picked : pick mark a with
  | none =>
    have miss : Digest.select mark st.1 a = none := by rw [Digest.select, picked]
    obtain ⟨cost, decision⟩ := bridge_skip loaded T mark visit (SaltWire.hide entry h)
      (n := n) (by omega) k st a miss
    rw [decision, cost, fee]
    refine start.bind (c := 0) ?_
    rintro t ⟨pc,f,_⟩
    have atInc : t.pc = 0x1364 := by rw [pc, DigestGate.nextPC, picked]; rfl
    have run := l.ready.skip live atInc f
    by_cases more : 0 < n
    · exact ⟨_, .steps run (.next (l.more more f))⟩
    · have atEnd : (advance t i).pc = 0x136c := if_neg (by unfold i; omega)
      have done := reject (h := h) atEnd
      refine ⟨5, .steps (o := 3) run ?_⟩
      exact done.bind (b' := 0) (o' := 0) (fun _ no => no.elim)
  | some place =>
    obtain ⟨take, follow⟩ := rest n k st s l place picked
    change 1 ≤ p.charge n k st a at take
    rw [show p.charge n k st a = 1 + (p.charge n k st a - 1) by omega]
    refine start.bind ?_
    rintro t ⟨pc,f,mem⟩
    have atJump : t.pc = 0x1360 := by rw [pc, DigestGate.nextPC, picked]; rfl
    obtain ⟨o',suffix⟩ := follow (t.setPC 0x1378) rfl (f.setPC _) mem
    exact ⟨_, .steps (jump atJump) suffix⟩

#print axioms Live.more
#print axioms Live.step
end Alias29.U2752.Signer.Scan
