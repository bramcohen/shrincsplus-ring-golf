import SignLogRingReadCalls2752
import SignLogA5RingWrites2752
import SignLogRingTwinTurn2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.Unary (Node)
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
variable {s t u v : MachineState} {h : Hash} {b n j i d : ℕ}

def atWord (s : MachineState) (p : Word) : Node :=
  ⟨s.getMem p,s.getMem (p+8),s.getMem (p+16)⟩

def target (s : MachineState) (j m : ℕ) (tag : Word) : Prop :=
  (m = j+1 ∧ tag = s.getReg .x29) ∨ (m = 0 ∧ tag = s.getReg .x31)

theorem target.move {m : ℕ} {tag : Word} (keep : Hold s t) :
    target t j m tag ↔ target s j m tag := by
  unfold target
  rw [keep.reg .x29 (by decide),keep.reg .x31 (by decide)]

private theorem paintedElsewhere (s : MachineState) (p : Word) (x : Word)
    (ne : x ≠ p + 16) (ne' : x ≠ p + 8) (ne'' : x ≠ p + 0) :
    painted s p x = s.getMem x := by rw [painted,if_neg ne,if_neg ne',if_neg ne'']

theorem Marked.read {p tag : Word} {m : ℕ} (r : Marked s t p tag)
    (pos : p = cell j) (hj : j ≤ 46) (hm : m ≤ 46) :
    (m = j ∧ s.getReg .x28 = tag → atWord t (cell m) = regs s) ∧
    (¬ (m = j ∧ s.getReg .x28 = tag) → atWord t (cell m) = atWord s (cell m)) := by
  subst p
  constructor
  · rintro ⟨rfl,hit⟩
    simp [atWord,regs,r.memory,hit,painted]
  intro no
  by_cases hit : s.getReg .x28 = tag
  · have ne : m ≠ j := fun e => no ⟨e,hit⟩
    have off (x : Word) (hx : Lane (cell m) x) : t.getMem x = s.getMem x := by
      rw [r.memory,if_pos hit]
      apply paintedElsewhere <;>
        rcases hx with rfl|rfl|rfl <;> intro e <;>
          have h := congrArg BitVec.toNat e <;>
          simp only [cell,w,BitVec.toNat_add,BitVec.toNat_ofNat] at h <;> omega
    simp only [atWord,off (cell m) (.inl (by simp)),off (cell m+8) (.inr (.inl rfl)),
      off (cell m+16) (.inr (.inr rfl))]
  · simp only [atWord,r.memory,if_neg hit]

theorem Turn.read (turn : Turn s t) (hj : j ≤ 45) (pos : s.getReg .x30 = slot j)
    (m : ℕ) (hm : m ≤ 46) :
    Value s t ∧
    (target s j m (s.getReg .x28) → atWord t (cell m) = regs s) ∧
    (¬ target s j m (s.getReg .x28) → atWord t (cell m) = atWord s (cell m)) := by
  obtain ⟨u,v,x,y,z,mem⟩ := turn.changes
  have p := x.read (pos.trans (cellSlot j).symm) (by omega) hm
  have q := y.read (j := 0) rfl (by decide) hm
  rw [x.serial,x.reg .x31 (by decide),x.value.regs_eq] at q
  have same : atWord t (cell m) = atWord v (cell m) := by
    unfold atWord MachineState.getMem
    rw [mem]
  have val : Value s t := ⟨z.low.trans (y.value.low.trans x.value.low),
    z.mid.trans (y.value.mid.trans x.value.mid),z.high.trans (y.value.high.trans x.value.high),
    z.radix.trans (y.value.radix.trans x.value.radix)⟩
  refine ⟨val,?_,?_⟩
  · rintro (e|e)
    · exact same.trans ((q.2 (fun a => by have := e.1; have := a.1; omega)).trans (p.1 e))
    · exact same.trans (q.1 e)
  · intro no
    exact same.trans ((q.2 (fun e => no (.inr e))).trans (p.2 (fun e => no (.inl e))))

def Wide (s t : MachineState) :=
  ∀ q : Word, 9696 ≤ q.toNat → t.getMem q = s.getMem q

theorem Wide.trans (a : Wide s t) (z : Wide t u) : Wide s u :=
  fun q hq => (z q hq).trans (a q hq)

theorem Marked.wide {p tag : Word} (r : Marked s t p tag)
    (pos : p = cell j) (hj : j ≤ 46) : Wide s t := by
  subst p
  intro q hq
  have ne (m : ℕ) (hm : m ≤ 16) : q ≠ cell j + BitVec.ofNat 64 m := by
    rintro rfl
    simp only [cell,w,BitVec.toNat_add,BitVec.toNat_ofNat] at hq
    omega
  rw [r.memory]
  split
  · rw [painted,if_neg (ne 16 (by decide)),if_neg (ne 8 (by decide)),if_neg (ne 0 (by decide))]
  · rfl

theorem Turn.wide (turn : Turn s t) (hj : j ≤ 45) (pos : s.getReg .x30 = slot j) :
    Wide s t := by
  obtain ⟨u,v,x,y,_,mem⟩ := turn.changes
  exact ((x.wide (pos.trans (cellSlot j).symm) (by omega)).trans
    (y.wide (j := 0) rfl (by decide))).trans (fun q _ => congrFun mem q)

#print axioms paintedElsewhere
#print axioms Wide.trans
#print axioms Marked.wide
#print axioms Turn.wide
#print axioms target.move
#print axioms Marked.read
#print axioms Turn.read
end Alias29.U2752.Signer.Scan.RingRows.Twin
