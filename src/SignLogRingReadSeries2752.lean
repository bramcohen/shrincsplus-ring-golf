import SignLogRingReadCalls2752
import SignLogA5RingWrites2752
import SignLogRingTwinTurn2752

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.Unary (Node)
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 22000

section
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
end

variable {s t u v : MachineState} {h : Hash} {b n j i d : ℕ}

/-- Complete the first remaining link at the radix in the register.
All later reads in the column have radix 131. -/
def closeAt (h : Hash) (hd base rad : Word) : ℕ → Node → Node
  | 0, x => x
  | n+1, x => Unary.ordinary h hd base n
      (Unary.decode (h (Unary.query hd (Unary.tag base n) x)) rad)

theorem closePlain (h : Hash) (hd base : Word) (n : ℕ) (x : Node) :
    closeAt h hd base 131 n x = Unary.ordinary h hd base n x := by
  cases n <;> rfl

def stepRadix (s : MachineState) (n k : ℕ) : Word :=
  if k = n then s.getReg .x3 else 131

/-- A completed column remembers the last write and the untouched
slots, for each possible slot of the current row. -/
structure Series (h : Hash) (s t : MachineState) (b n j : ℕ) : Prop where
  wide : Wide s t
  endValue : closeAt h (s.getMem 4096) (w b) (s.getReg .x3) n (regs s) = regs t
  read : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (b+256*k)) →
    closeAt h (s.getMem 4096) (w b) (stepRadix s n k) k (atWord t (cell m)) = regs t
  keep : ∀ m, m ≤ 46 → (∀ k, k ≤ n → ¬ target s j m (w (b+256*k))) →
    atWord t (cell m) = atWord s (cell m)

theorem Series.zero (turn : Turn s t) (hj : j ≤ 45) (pos : s.getReg .x30 = slot j)
    (tag : s.getReg .x28 = w (b+256*0)) : Series h s t b 0 j := by
  have value := (turn.read hj pos 0 (by decide)).1.regs_eq
  refine ⟨turn.wide hj pos,value.symm,?_,?_⟩
  · intro m hm k hk hit
    have e : k = 0 := by omega
    subst k
    rw [← tag] at hit
    exact ((turn.read hj pos m hm).2.1 hit).trans value.symm
  · intro m hm no
    apply (turn.read hj pos m hm).2.2
    rw [tag]
    exact no 0 le_rfl

structure LinkRead (h : Hash) (s t : MachineState) : Prop where
  step : regs t = Unary.decode
    (h (Unary.query (s.getMem 4096) (s.getReg .x28 - 256) (regs s))) (s.getReg .x3)
  reset : t.getReg .x3 = 131

theorem linkRead (h : Hash) (p : Port s) (pad : s.getMem 4112 = 0) :
    LinkRead h s (readLink.res.toState (answer h (link.res.toState s))) := by
  have q : Port (link.res.toState s) := ⟨p.mode,p.input,p.len,p.output⟩
  refine ⟨?_,rfl⟩
  rw [readLinkValue q,linkPacket p pad]
  rfl

theorem tagDown (fit : b+256*(n+1) < 2^64) :
    w (b+256*(n+1)) - 256 = Unary.tag (w b) n := by
  change w _ - w 256 = w b + w (256*n)
  rw [w_add,w,w,bv_ofNat_sub (by omega) fit]
  congr 1 <;> omega

end Alias29.U2752.Signer.Scan.RingRows.Twin
