import SignLogRingReadLine2752
import ReaderInstalledForwardLog2752

/-! See docs/reduction/ReaderInstalledProducer2752.md §22. -/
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

def firstNode (h : Hash) (s : MachineState) (j i n : ℕ) : Node :=
  if s.getReg .x31 = 0 then
    Unary.decode (h (pairQuery (s.getMem 4096) (w (initial i j+256*n))
      (labelPair s j i).1 (labelPair s j i).2)) 131
  else seedNode (h (Unary.query (s.getMem 4096) (w (initial i j) + w (256*35))
    ⟨s.getMem 16,s.getMem 24,0⟩))

structure ForwardData (h : Hash) (s t : MachineState) (j i n : ℕ) : Prop where
  finalNode : labelAt t j i = closeAt h (s.getMem 4096) (w (initial i j))
    (capRad s n n) n (firstNode h s j i n)
  marked : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (initial i j+256*k)) →
    atWord t (cell m) = cutNode h (s.getMem 4096) (w (initial i j)) k n
      (capRad s n n) (firstNode h s j i n)

theorem ForwardColumnWay.erase (way : ForwardColumnWay h d j i n s t) :
    ColumnWay h d j i n s t := by
  obtain ⟨a,e,start,f,l,eq,path⟩ := way.steps
  exact ⟨way.site,way.frame,way.want,way.guard,way.radix,a,e,start.toColumnStart,
    f,l,eq,fun pad => (path pad).toSeries⟩

theorem ForwardColumnWay.data (way : ForwardColumnWay h d j i n s t) (hi : i < 2049)
    (pad : s.getMem 4112 = 0) (cond : ColumnInput d j s) :
    ForwardData h s t j i n := by
  obtain ⟨a,e,start,f,l,rfl,path⟩ := way.steps
  have site := way.site.keep (f.trans l)
  have run := path pad
  have rad : a.getReg .x3 = capRad s n n := by
    by_cases z : s.getReg .x31 = 0
    · simp [capRad,z,start.rad z,cond.pair z]
    · simp [capRad,z,start.seed z]
  have init : regs a = firstNode h s j i n := by
    unfold firstNode
    split
    next z => exact start.toColumnStart.parent way.site pad z (cond.pair z)
    next nz =>
      obtain ⟨read,base⟩ := start.actual nz
      have val := read.2 pad
      rw [base] at val
      exact val
  constructor
  · have eq := run.endValue
    rw [f.mem 4096 (by decide),rad,init] at eq
    exact (saveRead site).trans eq.symm
  · intro m hm k hk hit
    have eq := run.cut m hm k hk ((target.move f).mpr hit)
    rw [f.mem 4096 (by decide),rad,init] at eq
    exact (savedCell site hi hm).trans eq

theorem PrefixCells.firstNode_eq (prev : PrefixCells h d j n i s u) :
    firstNode h u j i n = firstNode h s j i n := by
  have same : labelPair u j i = labelPair s j i := by
    unfold labelPair
    rw [prev.src _ (Nat.mod_lt _ (by decide)),prev.src _ (Nat.mod_lt _ (by decide))]
  unfold firstNode
  rw [prev.guard,same,prev.frame 4096 (by decide),prev.frame 16 (by decide),
    prev.frame 24 (by decide)]

theorem ForwardLine.cells (line : ForwardLine h d j n s i t)
    (hi : i ≤ 2049) (hj : j ≤ 45) (hn : n < 64)
    (pad : s.getMem 4112 = 0) (cond : ColumnInput d j s) :
    PrefixCells h d j n i s t ∧ ∀ c, c < i → ForwardData h s t j c n := by
  induction line with
  | zero =>
    exact ⟨Line.cells .zero hi hj hn pad cond,fun c hc => (Nat.not_lt_zero c hc).elim⟩
  | @succ i u t line way ih =>
    have bound : i < 2049 := hi
    obtain ⟨prev,old⟩ := ih (by omega)
    have zero := (prev.frame 4112 (by decide)).trans pad
    refine ⟨prev.step way.erase bound hj hn pad,?_⟩
    intro c hc
    by_cases last : c = i
    · subst c
      have cur := way.data bound zero prev.input
      have rad : capRad u n n = capRad s n n := by rw [capRad,capRad,prev.guard]
      constructor
      · have eq := cur.finalNode
        rw [prev.frame 4096 (by decide),rad,prev.firstNode_eq] at eq
        exact eq
      · intro m hm k hk hit
        have eq := cur.marked m hm k hk (prev.test.mpr hit)
        rw [prev.frame 4096 (by decide),rad,prev.firstNode_eq] at eq
        exact eq
    · have lt : c < i := by omega
      have same := way.erase.preserve bound zero (lt.trans bound) (.inl ⟨rfl,lt⟩)
      constructor
      · exact same.trans (old c lt).finalNode
      · intro m hm k hk hit
        have unchanged : atWord t (cell m) = atWord u (cell m) := by
          apply (way.erase.result bound zero prev.input).2 m hm
          intro r hr yes
          exact serial_ne bound hj lt (hk.trans_lt hn) (hr.trans_lt hn)
            (target.tag_unique hit (prev.test.mp yes))
        exact unchanged.trans ((old c lt).marked m hm k hk hit)

#print axioms ForwardColumnWay.erase
#print axioms ForwardColumnWay.data
#print axioms PrefixCells.firstNode_eq
#print axioms ForwardLine.cells
end Alias29.U2752.Signer.Scan.RingRows.Twin
