import SignLogRingReadPaint2752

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

/- See ReaderLowSeries2752. -/
def Follows (h : Hash) (hd : Word) (b n : ℕ) (rad : ℕ → Word)
    (X : ℕ → Node) : Prop :=
  ∀ e, e < n →
    Unary.decode (h (Unary.query hd (Unary.tag (w b) e) (X (e+1))))
      (rad (e+1)) = X e

def PaintedAt (h : Hash) (s t : MachineState) (b n j : ℕ) : Prop :=
  ∀ X : ℕ → Node, regs s = X n →
    Follows h (s.getMem 4096) b n (stepRadix s n) X →
    ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (b+256*k)) →
      atWord t (cell m) = X k

/-- A completed column remembers the last write and the untouched
slots, for each possible slot of the current row. -/
structure Series (h : Hash) (s t : MachineState) (b n j : ℕ) : Prop where
  wide : Wide s t
  endValue : closeAt h (s.getMem 4096) (w b) (s.getReg .x3) n (regs s) = regs t
  read : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (b+256*k)) →
    closeAt h (s.getMem 4096) (w b) (stepRadix s n k) k (atWord t (cell m)) = regs t
  keep : ∀ m, m ≤ 46 → (∀ k, k ≤ n → ¬ target s j m (w (b+256*k))) →
    atWord t (cell m) = atWord s (cell m)
  paint : PaintedAt h s t b n j

theorem Series.zero (turn : Turn s t) (hj : j ≤ 45) (pos : s.getReg .x30 = slot j)
    (tag : s.getReg .x28 = w (b+256*0)) : Series h s t b 0 j := by
  have value := (turn.read hj pos 0 (by decide)).1.regs_eq
  refine ⟨turn.wide hj pos,value.symm,?_,?_,?_⟩
  · intro m hm k hk hit
    have e : k = 0 := by omega
    subst k
    rw [← tag] at hit
    exact ((turn.read hj pos m hm).2.1 hit).trans value.symm
  · intro m hm no
    apply (turn.read hj pos m hm).2.2
    rw [tag]
    exact no 0 le_rfl
  · intro X seed _ m hm k hk hit
    obtain rfl : k = 0 := by omega
    rw [← tag] at hit
    exact ((turn.read hj pos m hm).2.1 hit).trans seed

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

#print axioms closePlain
#print axioms Series.zero
#print axioms linkRead
#print axioms tagDown
end Alias29.U2752.Signer.Scan.RingRows.Twin
