import SignLogRingReadStep2752

/-! See docs/reduction/ReaderInstalledProducer2752.md §19. -/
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

/-- The actual forward value before the link at degree k.
See ReaderInstalledProducer2752 §19. -/
def cutNode (h : Hash) (hd base : Word) (k : ℕ) : ℕ → Word → Node → Node
  | 0, _, x => x
  | n+1, rad, x => if k = n+1 then x else
      cutNode h hd base k n 131 (Unary.decode (h (Unary.query hd (Unary.tag base n) x)) rad)

structure ForwardSeries (h : Hash) (s t : MachineState) (b n j : ℕ) : Prop
    extends Series h s t b n j where
  cut : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (b+256*k)) →
    atWord t (cell m) = cutNode h (s.getMem 4096) (w b) k n (s.getReg .x3) (regs s)

theorem ForwardSeries.zero (turn : Turn s t) (hj : j ≤ 45) (pos : s.getReg .x30 = slot j)
    (tag : s.getReg .x28 = w (b+256*0)) : ForwardSeries h s t b 0 j := by
  refine ⟨Series.zero turn hj pos tag,?_⟩
  · intro m hm k hk hit
    have e : k = 0 := by omega
    subst k
    rw [← tag] at hit
    exact (turn.read hj pos m hm).2.1 hit

theorem ForwardSeries.succ (turn : Turn s t) (hj : j ≤ 45) (pos : s.getReg .x30 = slot j)
    (tag : s.getReg .x28 = w (b+256*(n+1))) (fit : b+256*(n+1) < 2^64)
    (call : Called t u (t.getReg .x28 - 256)) (off : LogCharge.OffPacket t u)
    (read : LinkRead h t u) (tail : ForwardSeries h u v b n j) :
    ForwardSeries h s v b (n+1) j := by
  have val := (turn.read hj pos 0 (by decide)).1
  have hold := turn.toHold.trans call.toHold
  have keepTop (m : ℕ) (hm : m ≤ 46) (hit : target s j m (w (b+256*(n+1)))) :
      atWord v (cell m) = atWord u (cell m) := by
      apply tail.keep m hm
      intro k hk h'
      have e := target.tag_unique hit ((target.move hold).mp h')
      have nat := congrArg BitVec.toNat e
      rw [w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
        Nat.mod_eq_of_lt (by omega)] at nat
      omega
  refine ⟨Series.succ turn hj pos tag fit call off read tail.toSeries,?_⟩
  intro m hm k hk hit
  rw [cutNode]
  by_cases same : k = n+1
  · subst k
    rw [if_pos rfl,keepTop m hm hit,offCell off m hm]
    rw [← tag] at hit
    exact (turn.read hj pos m hm).2.1 hit
  · rw [if_neg same]
    have eq := tail.cut m hm k (by omega) ((target.move hold).mpr hit)
    rw [read.reset,read.step,hold.mem 4096 (by decide),turn.mem 4096 (by decide),
      turn.serial,tag,tagDown fit,val.regs_eq,val.radix] at eq
    exact eq

#print axioms cutNode
#print axioms ForwardSeries.zero
#print axioms ForwardSeries.succ
end Alias29.U2752.Signer.Scan.RingRows.Twin
