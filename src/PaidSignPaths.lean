import PaidRetryMoment
import HonestSaltHistory
import SignLoopTermination
import VerificationFixedHash

/-! Section 3.3. Charge the RV64 signer along a stateful paid retry tape.
The machine keeps the same hash through setup, attempts and exhaustion.
The tape reads consecutive salts starting at that hash's seed answer. -/

namespace Alias29.U2752.PaidSign
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry SignLoop
set_option autoImplicit false

variable {im : Image} {h : Hash} {post final : MachineState → Prop}
    {s : MachineState} {b c : Nat}

/-- A fixed-hash segment with just the compression allowance exposed.
The ordinary-cycle cost may depend on the state reached. -/
def Piece (im : Image) (h : Hash) (post : MachineState → Prop) (s : MachineState)
    (b : Nat) : Prop := ∃ o, FixedSegment im h post s b o

theorem Piece.bind (head : Piece im h post s b)
    (tail : ∀ t, post t → Piece im h final t c) : Piece im h final s (b + c) := by
  obtain ⟨_, run⟩ := head
  induction run with
  | next hp => simpa using tail _ hp
  | closed path => exact ⟨_, .closed (path.weaken (by omega) le_rfl)⟩
  | steps st _ ih =>
    obtain ⟨_, done⟩ := ih
    exact ⟨_, .steps st done⟩
  | hash op mode valid _ ih =>
    obtain ⟨_, done⟩ := ih
    rw [Nat.add_assoc]
    exact ⟨_, .hash op mode valid done⟩
  | weaken _ hb _ ih =>
    obtain ⟨_, done⟩ := ih
    exact ⟨_, done.weaken (Nat.add_le_add_right hb _) le_rfl⟩

abbrev Ready (S : Type) := Nat → Nat → S → MachineState → Prop

variable {S : Type} {r : Registers} {fuel slots finish : Nat} {ready : Ready S}
    {p : PaidLoop S (BitVec 256)} {entry : MachineState}

/-- The last segment of an issue is paid by that visit. A stop or
fault on any branch needs no continuation. -/
def after (ready : Ready S) (r : Registers) (s : MachineState) (n k : Nat)
    (d : Decision S) (t : MachineState) : Prop :=
  match d with
  | .issue => False
  | .skip x => ready n (k+1) x t ∧ r.advance s t false
  | .retry x => ready n k x t ∧ r.advance s t true

/-- Discharge a scan in `Attempts.step` by preparing the actual ECALL
without hashes and spending one block on the current salt. Its answer
goes to both the machine and the paid visit. The rest of the visit may
use any number of blocks within the remaining allowance. -/
theorem scan {u t : MachineState} (n k : Nat) (x : S)
    (prep : Piece im h (Eq t) u 0)
    (op : fetch im t = some (.base .ECALL)) (mode : t.getReg .x5 = 0)
    (valid : hashArgumentsValid t = true)
    (query : hashInput t = index entry h (fuel - (n+1))) :
    let a := h (index entry h (fuel - (n+1)))
    1 ≤ p.charge n k x a →
    Piece im h (after ready r u n k (p.visit n k x a)) (writeHash t a) (p.charge n k x a - 1) →
    Piece im h (after ready r u n k (p.visit n k x a)) u (p.charge n k x a) := by
  intro a pay rest
  rw [← Nat.zero_add (p.charge n k x a)]
  refine prep.bind ?_
  intro v eq
  subst v
  obtain ⟨o, tail⟩ := rest
  have one : (hashInput t).blocks = 1 := by rw [query]; rfl
  have whole : FixedSegment im h (after ready r u n k (p.visit n k x a)) t
      ((hashInput t).blocks + (p.charge n k x a - 1)) o :=
    .hash op mode valid (by rw [query]; exact tail)
  exact ⟨o, whole.weaken (by omega) le_rfl⟩

/-- The invariant relates the two remaining counters, the model state
and the machine at the start of the next visit. A charge may depend on
the current answer and everything the model has already seen. -/
structure Attempts (im : Image) (h : Hash) (entry : MachineState) (r : Registers)
    (fuel slots : Nat) (p : PaidLoop S (BitVec 256)) (ready : Ready S) (finish : Nat) : Prop where
  exit : ∀ n ≤ fuel, ∀ k ≤ slots, n = 0 ∨ k = 0 → ∀ x u,
    ready n k x u → r.left slots n k u → Piece im h (fun _ => False) u finish
  step : ∀ n < fuel, ∀ k < slots, ∀ x u,
    ready (n+1) (k+1) x u → r.left slots (n+1) (k+1) u →
    let a := h (index entry h (fuel - (n+1)))
    Piece im h (after ready r u n k (p.visit n k x a)) u (p.charge n k x a)

attribute [local irreducible] index

theorem Attempts.close (paths : Attempts im h entry r fuel slots p ready finish)
    (fits : slots < 2^64) (n k : Nat) (hn : n ≤ fuel) (hk : k ≤ slots)
    (x : S) (u : MachineState) (hu : ready n k x u) (count : r.left slots n k u)
    (tape : Fin n → BitVec 256) (read : ∀ j, tape j = h (index entry h (fuel - n + j.val))) :
    Piece im h (fun _ => False) u (p.blocks n k x tape + finish) := by
  induction n generalizing k x u with
  | zero =>
    rw [PaidLoop.blocks, Nat.zero_add]
    exact paths.exit 0 hn k hk (Or.inl rfl) x u hu count
  | succ n ih =>
    cases k with
    | zero =>
      rw [PaidLoop.blocks, Nat.zero_add]
      exact paths.exit _ hn 0 hk (Or.inr rfl) x u hu count
    | succ k =>
      have head := paths.step n hn k hk x u hu count
      have first : tape 0 = h (index entry h (fuel - (n+1))) := read 0
      have rest (j : Fin n) : tape j.succ = h (index entry h (fuel - n + j.val)) := by
        rw [read, Fin.val_succ, show fuel - (n+1) + (j.val + 1) = fuel - n + j.val by omega]
      dsimp only at head
      rw [← first] at head
      rw [PaidLoop.blocks, Nat.add_assoc]
      refine head.bind ?_
      intro t ht
      cases d : p.visit n k x (tape 0) with
      | issue => simp [d, after] at ht
      | skip y =>
        rw [d] at ht
        exact ih (k+1) (by omega) hk y t ht.1 (Registers.decrease fits count ht.2) _ rest
      | retry y =>
        rw [d] at ht
        exact ih k (by omega) (by omega) y t ht.1 (Registers.decrease fits count ht.2) _ rest

/-- Reserve the entry and exhaustion allowances in setup. The latter
may be zero when the final visit itself pays for exhaustion. -/
def Paths (im : Image) (h : Hash) (entry : MachineState) (r : Registers)
    (fuel slots : Nat) (p : PaidLoop S (BitVec 256)) : Prop :=
  ∃ ready pre finish, pre + finish ≤ p.setup ∧
    Piece im h (fun t => ready fuel slots p.start t ∧ r.start fuel t) entry pre ∧
    Attempts im h entry r fuel slots p ready finish

def count (entry : MachineState) (h : Hash) (fuel slots : Nat)
    (p : PaidLoop S (BitVec 256)) :=
  p.setup + p.blocks fuel slots p.start (fun i => h (index entry h i.val))

/-- This includes unsuccessful executions and prefixes cut off at the
instruction limit. No termination or success hypothesis is needed. -/
theorem Paths.run {sub : Submission} {i : Input sub.sizes .sign}
    (paths : Paths (sub.image .sign) h (initialState sub .sign i) r fuel slots p)
    (fits : slots < 2^64) :
    (evalWithAnswerFn h (sub.run .sign i)).compressions ≤
      count (initialState sub .sign i) h fuel slots p := by
  obtain ⟨ready, pre, finish, setup, head, visits⟩ := paths
  let entry := initialState sub .sign i
  let tape (j : Fin fuel) := h (index entry h j.val)
  have run : Piece (sub.image .sign) h (fun _ => False) entry
      (pre + (p.blocks fuel slots p.start tape + finish)) := by
    refine head.bind ?_
    rintro t ⟨ht, scan, lim, used⟩
    exact visits.close fits _ _ le_rfl le_rfl p.start t ht
      (by simp [Registers.left, scan, lim, used]) _ (by intro j; rw [Nat.sub_self, Nat.zero_add])
  obtain ⟨_, path⟩ := run
  rw [sub.run_compressions, count]
  refine (path.sound CYCLE_LIMIT).1.trans ?_
  unfold tape entry
  omega

#print axioms Piece.bind
#print axioms scan
#print axioms Attempts.close
#print axioms Paths.run
end Alias29.U2752.PaidSign
