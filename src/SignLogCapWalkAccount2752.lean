import SignLogCapWalkBudget2752
import SignLogCapWalkStore2752
namespace Alias29.U2752.LogCap.OwnerWalk
section
open LogHeads.Bucket.Site.ChildInsert
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def tested (n r : Nat) := n/2 * ((n+1)/2) + r

theorem tested_scan (n r k : Nat) : tested n (r+k) = tested n r + k :=
  (Nat.add_assoc _ _ _).symm

theorem tested_advance (n : Nat) : tested n ((n+1)/2) = tested (n+1) 0 := by
  unfold tested
  rw [show (n+1+1)/2 = n/2+1 by omega,Nat.add_zero,Nat.mul_add,Nat.mul_one,
    Nat.mul_comm ((n+1)/2)]
  rfl

theorem tested_bound {n r c : Nat} (active : n/2 + 1 ≤ c)
    (peer : (n+1)/2 ≤ c) (offset : r ≤ (n+1)/2) :
    tested n r ≤ c*c := by
  have step : tested n r ≤ tested n ((n+1)/2) := Nat.add_le_add_left offset _
  rw [tested_advance] at step
  apply Nat.le_trans step
  unfold tested
  exact Nat.mul_le_mul peer (by omega)

theorem tested_idle {n c : Nat} (left : (n+1)/2 ≤ c) (right : n/2 ≤ c) :
    tested n 0 ≤ c*c := by
  rw [tested,Nat.add_zero]
  exact Nat.mul_le_mul right left

def twins (n : Nat) := n*(n-1)/2

theorem twins_step (n : Nat) : twins (n+1) = twins n + n := by
  have eq : n*(n-1) + n = n*n := by
    cases n with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one,← Nat.mul_succ]
  unfold twins
  rw [Nat.succ_sub_one,Nat.succ_mul]
  omega

theorem twins_bound {n probes c : Nat} (room : n < c) (work : probes ≤ n) :
    twins n + probes ≤ twins c := by
  have first := Nat.add_le_add_left work (twins n)
  rw [← twins_step] at first
  apply Nat.le_trans first
  exact Nat.div_le_div_right (Nat.mul_le_mul room (Nat.sub_le_sub_right room 1))
end
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure Account where
  c : Nat → Nat
  swept : Nat → Nat

namespace Account

def empty : Account := ⟨fun _ => 0, fun _ => 0⟩

def bump (a : Account) (r : Nat) : Account :=
  ⟨fun x => if x = r then a.c r + 1 else a.c x, a.swept⟩

def scan (a : Account) (r v : Nat) : Account :=
  ⟨a.c, fun x => if x = r then a.swept r + v else a.swept x⟩

structure Valid (h : Height) (a : Account) : Prop where
  cap : ∀ r, 2 ≤ r → r < 2*h.count → a.c r ≤ (childLayout h).cap r
  swept : ∀ r, 2 ≤ r → r < h.count →
    a.swept r ≤ (childLayout h).cap (2*r) * (childLayout h).cap (2*r)

theorem valid_empty (h : Height) : Valid h empty :=
  ⟨fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end Account

def supplier (r step : Nat) := 2*r + step%2
def peer (r step : Nat) := 2*r + (1 - step%2)
def width (step : Nat) := (step+1)/2

theorem sides (r step : Nat) :
    (supplier r step = 2*r ∧ peer r step = 2*r+1) ∨
    (supplier r step = 2*r+1 ∧ peer r step = 2*r) := by
  unfold supplier peer
  omega

theorem supplier_half (r step : Nat) : supplier r step / 2 = r := by
  unfold supplier; omega

theorem peer_half (r step : Nat) : peer r step / 2 = r := by
  unfold peer; omega

variable {h : Height} {a b : Account} {s t : MachineState} {r depth step off extra : Nat}
  {cur : Word}

structure Control (s : MachineState) (r step : Nat) (cur : Word) : Prop where
  step : TopSeek.word s (framePtr r) 24 = BitVec.ofNat 64 step
  cur : TopSeek.word s (framePtr r) 28 = cur

theorem Control.move (k : Control s r step cur)
    (same : t.getMem (framePtr r+24) = s.getMem (framePtr r+24)) : Control t r step cur := by
  constructor
  · change (extractWord32 (t.getMem (framePtr r+24)) 0).zeroExtend 64 = _
    rw [same]; exact k.step
  · change (extractWord32 (t.getMem (framePtr r+24)) 1).zeroExtend 64 = _
    rw [same]; exact k.cur

theorem supplier_next (r step : Nat) : supplier r (step+1) = peer r step := by
  unfold supplier peer; omega

theorem peer_next (r step : Nat) : peer r (step+1) = supplier r step := by
  unfold supplier peer; omega

structure Lengths (a : Account) (r step extra : Nat) : Prop where
  draw : a.c (supplier r step) = step/2 + extra
  other : a.c (peer r step) = width step

theorem Lengths.retain (len : Lengths a r step extra)
    (same : ∀ x, x/2 = r → b.c x = a.c x) : Lengths b r step extra :=
  ⟨(same _ (supplier_half r step)).trans len.draw, (same _ (peer_half r step)).trans len.other⟩

theorem Lengths.bump (len : Lengths a r step 0) :
    Lengths (a.bump (supplier r step)) r step 1 := by
  have ne : peer r step ≠ supplier r step := by have := sides r step; omega
  constructor
  · simp [Account.bump, len.draw]
  · simpa only [Account.bump, if_neg ne] using len.other

theorem Lengths.next (len : Lengths a r step 1) : Lengths a r (step+1) 0 := by
  constructor
  · rw [supplier_next, len.other]; unfold width; omega
  · rw [peer_next, len.draw]; unfold width; omega

theorem Lengths.scan (len : Lengths a r step extra) (q v : Nat) :
    Lengths (a.scan q v) r step extra := ⟨len.draw, len.other⟩

structure Idle (a : Account) (s : MachineState) (r step : Nat) : Prop where
  ctrl : Control s r step 0
  len : Lengths a r step 0
  swept : a.swept r = tested step 0

structure Scanning (a : Account) (s : MachineState) (r step off : Nat) (cur : Word) : Prop where
  ctrl : Control s r step cur
  len : Lengths a r step 1
  swept : a.swept r = tested step off
  le : off ≤ width step

/-- The saved cursor after `off` tests of the partner row. -/
def partnerWord (h : Height) (r step off : Nat) : Word :=
  BitVec.ofNat 64 ((childLayout h).slot (peer r step) off)

def Rest (h : Height) (a : Account) (s : MachineState) (r : Nat) : Prop :=
  (∃ step, Idle a s r step) ∨
  (∃ step off, 0 < off ∧ Scanning a s r step off (partnerWord h r step off))

theorem Rest.move (row : Rest h a s r)
    (same : t.getMem (framePtr r+24) = s.getMem (framePtr r+24))
    (lens : ∀ x, x/2 = r → b.c x = a.c x) (index : b.swept r = a.swept r) : Rest h b t r := by
  rcases row with ⟨k, idle⟩ | ⟨k, o, pos, live⟩
  · exact .inl ⟨k, idle.ctrl.move same, idle.len.retain lens, index.trans idle.swept⟩
  · exact .inr ⟨k, o, pos, live.ctrl.move same, live.len.retain lens, index.trans live.swept,
      live.le⟩

theorem Idle.back (row : Idle a s r step)
    (same : t.getMem (framePtr r+24) = s.getMem (framePtr r+24)) :
    Scanning (a.bump (supplier r step)) t r step 0 0 :=
  ⟨row.ctrl.move same, row.len.bump, row.swept, Nat.zero_le _⟩

/-- Every internal frame other than `active` is at rest. -/
def Others (h : Height) (a : Account) (s : MachineState) (active : Nat) : Prop :=
  ∀ r, 2 ≤ r → r < h.count → r ≠ active → Rest h a s r

def AllRows (h : Height) (a : Account) (s : MachineState) : Prop :=
  ∀ r, 2 ≤ r → r < h.count → Rest h a s r

theorem AllRows.others (rows : AllRows h a s) (active : Nat) : Others h a s active :=
  fun r lo hi _ => rows r lo hi

structure Waiting (h : Height) (a : Account) (s : MachineState) (r step : Nat) : Prop where
  inner : 1 ≤ r ∧ r < h.count
  ctrl : Control s r step 0
  len : Lengths a r step 0
  deep : 2 ≤ r → a.swept r = tested step 0 ∧ a.c r < (childLayout h).cap r

inductive Stack (h : Height) (a : Account) (s : MachineState) : Nat → Nat → Prop where
  | root : Stack h a s 1 0
  | push {r depth step : Nat} : Stack h a s r depth → Waiting h a s r step →
      Stack h a s (supplier r step) (depth+1)

theorem Stack.bounds (path : Stack h a s r depth) :
    1 ≤ r ∧ depth ≤ r ∧ (depth = 0 ↔ r = 1) := by
  induction path with
  | root => omega
  | @push j n k _ wait ih =>
    have := wait.inner
    unfold supplier
    omega

/-- Each push at least doubles the frame number. -/
theorem Stack.pow (path : Stack h a s r depth) : 2^depth ≤ r := by
  induction path with
  | root => exact le_rfl
  | @push j n k _ _ ih =>
    rw [pow_succ]
    unfold supplier
    omega

theorem Stack.move (path : Stack h a s r depth)
    (mem : ∀ x, x < r → t.getMem (framePtr x+24) = s.getMem (framePtr x+24))
    (lens : ∀ x, x/2 < r → b.c x = a.c x)
    (index : ∀ x, x < r → b.swept x = a.swept x) : Stack h b t r depth := by
  induction path with
  | root => exact .root
  | @push j n k _ wait ih =>
    have hj := wait.inner
    have lt : j < supplier j k := by unfold supplier; omega
    have earlier := ih (fun z hz => mem z (hz.trans lt))
      (fun z hz => lens z (hz.trans lt)) (fun z hz => index z (hz.trans lt))
    refine .push earlier ⟨wait.inner, wait.ctrl.move (mem _ lt),
      wait.len.retain (fun z hz => lens z (by omega)), ?_⟩
    intro lo
    rw [index j lt, lens j (by omega)]
    exact wait.deep lo

theorem Stack.scan (path : Stack h a s r depth) (v : Nat)
    (mem : ∀ x, x < r → t.getMem (framePtr x+24) = s.getMem (framePtr x+24)) :
    Stack h (a.scan r v) t r depth :=
  path.move mem (fun _ _ => rfl) (fun x lt => by simp [Account.scan, lt.ne])
end
end Alias29.U2752.LogCap.OwnerWalk
