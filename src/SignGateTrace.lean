import SignGatePaid
import IssuedPaths

/-!
# Fixed-hash segments with a trace, and the traced scan of the 2,752 signer

Statement.

* `TFixed im h post s tr b o` is `FixedSegment im h post s b o` that also records `tr`, the hash
  queries made on the path, in order. It has no stopping constructor (as `Counter.TPrefix`):
  it describes paths that reach `post`; stopping paths are not covered here. `TPiece im h post s tr b := ∃ o, TFixed im h post s tr b o`.
  - `TFixed.toFixed`, `TPiece.toPiece`: forgetting the trace gives `FixedSegment` and
    `PaidSign.Piece`;
  - `TFixed.bind`, `TPiece.bind`: sequencing appends the traces (`tr ++ tr'`), adding budgets.
* `Ready.tsegment`: from `Ready entry h i s` and `TargetReady s mark`, the scan is a traced
  segment with exactly one query, `SaltWire.index entry h i`, one block and `101 + ticks a`
  cycles, ending at `nextPC 0x1358 mark a` with `Frame s t` and the reply memory (the traced
  form of `Ready.segment`).
* `Ready.tskip`: if moreover `pick mark a = none` and `i < 2^25`, the scan plus the skip tail
  reach `advance t i` with the same single query, one block and `103 + ticks a` cycles.

What is tied to the image: the scan facts come from `SignGateRoute`, `SignGateBranch` and
`SignGatePaid` on main. The issuing and retry paths (`Marked`) are not here.
-/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Issued (QueryAt)
open Alias29.Contest.SaltWire
open Uniform2752.Digest (Mark pick)
open DigestGate (ticks nextPC)
set_option autoImplicit false

inductive TFixed (im : Image) (h : Hash) (post : MachineState → Prop) :
    MachineState → List Query → Nat → Nat → Prop where
  | next {s} (hp : post s) : TFixed im h post s [] 0 0
  | steps {s t k c tr b o} (run : Steps im s k c t) (tail : TFixed im h post t tr b o) :
      TFixed im h post s tr b (c + o)
  | hash {s q tr b o} (op : QueryAt im q s) (tail : TFixed im h post (writeHash s (h q)) tr b o) :
      TFixed im h post s (q :: tr) (q.blocks + b) o
  | weaken {s tr b o B O} (run : TFixed im h post s tr b o) (hb : b ≤ B) (ho : o ≤ O) :
      TFixed im h post s tr B O

def TPiece (im : Image) (h : Hash) (post : MachineState → Prop) (s : MachineState)
    (tr : List Query) (b : Nat) : Prop := ∃ o, TFixed im h post s tr b o

variable {im : Image} {h : Hash} {post final : MachineState → Prop} {s : MachineState}
  {tr : List Query} {b o : Nat}

theorem TFixed.toFixed (run : TFixed im h post s tr b o) : FixedSegment im h post s b o := by
  induction run with
  | next hp => exact .next hp
  | steps run _ ih => exact .steps run ih
  | hash op _ ih =>
    have e := op.input
    subst e
    exact .hash op.op op.mode op.valid ih
  | weaken _ hb ho ih => exact .weaken ih hb ho

theorem TPiece.toPiece (run : TPiece im h post s tr b) : PaidSign.Piece im h post s b := by
  obtain ⟨o, r⟩ := run
  exact ⟨o, r.toFixed⟩

theorem TFixed.bind {tr' : List Query} {b' o' : Nat} (run : TFixed im h post s tr b o)
    (tail : ∀ t, post t → TFixed im h final t tr' b' o') :
    TFixed im h final s (tr ++ tr') (b + b') (o + o') := by
  induction run with
  | next hp => simpa using tail _ hp
  | @steps s t k c tr b o run _ ih =>
    rw [Nat.add_assoc]
    exact .steps run ih
  | @hash s q tr b o op _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .hash op ih
  | weaken _ hb ho ih => exact .weaken ih (Nat.add_le_add_right hb _) (Nat.add_le_add_right ho _)

theorem TPiece.bind {tr' : List Query} {b' : Nat} (run : TPiece im h post s tr b)
    (tail : ∀ t, post t → TPiece im h final t tr' b') :
    TPiece im h final s (tr ++ tr') (b + b') := by
  obtain ⟨o, r⟩ := run
  induction r with
  | next hp => simpa using tail _ hp
  | @steps s t k c tr b o run _ ih =>
    obtain ⟨o', r'⟩ := ih
    exact ⟨c + o', .steps run r'⟩
  | @hash s q tr b o op _ ih =>
    obtain ⟨o', r'⟩ := ih
    rw [List.cons_append, Nat.add_assoc]
    exact ⟨o', .hash op r'⟩
  | weaken _ hb _ ih =>
    obtain ⟨o', r'⟩ := ih
    exact ⟨o', .weaken r' (Nat.add_le_add_right hb _) le_rfl⟩

variable {entry t : MachineState} {i : Nat} {mark : Mark}

theorem Ready.tsegment (r : Ready entry h i s) (target : TargetReady s mark) :
    let a := h (Alias29.Contest.SaltWire.index entry h i)
    TFixed image h (fun t => t.pc = nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ p, t.getMem p = (reply s a).getMem p) s [Alias29.Contest.SaltWire.index entry h i] 1 (101 + ticks a) := by
  intro a
  obtain ⟨u, tail, pc, f, mem⟩ := r.route target a
  obtain ⟨prep, at', one, _⟩ := r.call
  have hq : TFixed image h (fun t => t.pc = nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ p, t.getMem p = (reply s a).getMem p) (atHash s) [Alias29.Contest.SaltWire.index entry h i]
      ((Alias29.Contest.SaltWire.index entry h i).blocks + 0) (89 + ticks a + 0) :=
    .hash at' (.steps tail (.next ⟨pc, f, mem⟩))
  rw [one] at hq
  rw [show 101 + ticks a = 12 + (89 + ticks a + 0) by omega]
  exact .steps prep hq

theorem Ready.tskip (r : Ready entry h i s) (target : TargetReady s mark)
    (miss : pick mark (h (Alias29.Contest.SaltWire.index entry h i)) = none) (live : i < 2^25) :
    ∃ t, Frame s t ∧ (∀ p, t.getMem p = (reply s (h (Alias29.Contest.SaltWire.index entry h i))).getMem p) ∧
      TFixed image h (Eq (advance t i)) s [Alias29.Contest.SaltWire.index entry h i] 1 (103 + ticks (h (Alias29.Contest.SaltWire.index entry h i))) := by
  let a := h (Alias29.Contest.SaltWire.index entry h i)
  obtain ⟨u, tail, pc, f, mem⟩ := r.route target a
  obtain ⟨prep, at', one, _⟩ := r.call
  have upc : u.pc = 0x1364 := by
    rw [pc, nextPC, miss]
    rfl
  have sk := r.skip live upc f
  refine ⟨u, f, mem, ?_⟩
  have hq : TFixed image h (Eq (advance u i)) (atHash s) [Alias29.Contest.SaltWire.index entry h i]
      ((Alias29.Contest.SaltWire.index entry h i).blocks + 0) ((89 + ticks a) + (2 + 0)) :=
    .hash at' (.steps tail (.steps sk (.next rfl)))
  rw [one] at hq
  show TFixed image h (Eq (advance u i)) s _ 1 (103 + ticks a)
  rw [show 103 + ticks a = 12 + ((89 + ticks a) + (2 + 0)) by omega]
  exact .steps prep hq

end Alias29.U2752.Signer.Scan
