import SignGatePaid
import LegacyImages2752

/-! Compression count of the real submission at a fixed hash.
The two remaining local obligations are startup to the scan and
continuation from the coordinates call on a marked answer. -/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece count)
open Uniform2752 Uniform2752.GiveUp
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k : Nat} {st : St} {Out : Type} {m : Message} {T : Tariff}
  {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}

private theorem close (p : PaidLoop St (BitVec 256))
    (step : ∀ n k st s, Live entry h mark inv (n+1) (k+1) st s →
      let a := h (SaltWire.index entry h (2^25 - (n+1)))
      Piece image h (after entry h mark inv n k (p.visit n k st a)) s (p.charge n k st a))
    (l : Live entry h mark inv n k st s)
    (tape : Fin n → BitVec 256)
    (read : ∀ j, tape j = h (SaltWire.index entry h (2^25 - n + j.val))) :
    Piece image h (fun _ => False) s (p.blocks n k st tape) := by
  induction n generalizing k s st with
  | zero => exact (Nat.lt_irrefl _ l.fuel.1).elim
  | succ n ih =>
    cases k with
    | zero => exact (Nat.lt_irrefl _ l.slot).elim
    | succ k =>
      have head := step n k st s l
      have upper := l.fuel.2
      have first : tape 0 = h (SaltWire.index entry h (2^25 - (n+1))) := read 0
      have more (j : Fin n) : tape j.succ = h (SaltWire.index entry h (2^25 - n + j.val)) := by
        rw [read, Fin.val_succ, show 2^25 - (n+1) + (j.val+1) = 2^25 - n + j.val by omega]
      dsimp only at head
      rw [← first] at head
      rw [PaidLoop.blocks]
      refine head.bind ?_
      intro t next
      change after entry h mark inv n k (p.visit n k st (tape 0)) t at next
      cases d : p.visit n k st (tape 0) with
      | issue => rw [d] at next; exact False.elim next
      | skip y => rw [d] at next; exact ih next _ more
      | retry y => rw [d] at next; exact ih next _ more

/-- Specialize the remaining local obligations to the actual loader,
mark, counters, index sequence and hidden table. Startup can also
terminate early, for example on a failed top tree. -/
def LocalPaths (entry : MachineState) (h : Hash) (m : Message) (T : Tariff) (mark : Mark)
    (visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)) : Prop :=
  let p := bridge2 T mark visit m entry (SaltWire.hide entry h)
  ∃ inv, Piece image h (Live entry h mark inv (2^25) 26 p.start) entry T.setup ∧
    Marked entry h mark inv p

theorem LocalPaths.bound (paths : LocalPaths entry h m T mark visit) (msg : Loop.Loaded entry m)
    (fee : T.skip = 1) (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute image fuel entry)).compressions ≤
      count entry h (2^25) 26 (bridge2 T mark visit m entry (SaltWire.hide entry h)) := by
  obtain ⟨inv,front,rest⟩ := paths
  let p := bridge2 T mark visit m entry (SaltWire.hide entry h)
  let tape (j : Fin (2^25)) := h (SaltWire.index entry h j.val)
  have run : Piece image h (fun _ => False) entry
      (T.setup + p.blocks (2^25) 26 p.start tape) := by
    refine front.bind ?_
    intro t live
    exact close p (fun _ _ _ _ l => l.step msg fee rest) live tape
      (by intro j; rw [Nat.sub_self,Nat.zero_add])
  obtain ⟨_,path⟩ := run
  exact (path.sound fuel).1

/-- The domination field of the signing average, pointwise in the
hash and input. The argument includes any prefix cut off at CYCLE_LIMIT.
No assumption on the distribution of visited answers is used. -/
theorem cost (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (paths : LocalPaths (initialState legacy2752 .sign (sk,m)) h m T mark visit) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  have msg := (Alias29.Images.StartupGuard.initial_inputs legacy2752 sk m rfl rfl
    layout_ok size_lt_limit).message
  exact (legacy2752.run_compressions h .sign (sk,m)).trans_le (paths.bound msg fee CYCLE_LIMIT)

#print axioms LocalPaths.bound
#print axioms cost
end Alias29.U2752.Signer.Scan
