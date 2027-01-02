import SignLogRingReadColumn2752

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

structure PrefixCells (h : Hash) (d j n i : ℕ) (s t : MachineState) : Prop where
  frame : Frame s t
  want : t.getReg .x29 = s.getReg .x29
  guard : t.getReg .x31 = s.getReg .x31
  input : ColumnInput d j t
  src : ∀ c, c < 2049 → labelAt t (j+1) c = labelAt s (j+1) c
  data : ∀ c, c < i → Computed h s t j c n
  keep : ∀ m, m ≤ 46 →
    (∀ c, c < i → ∀ k, k ≤ n → ¬ target s j m (w (initial c j+256*k))) →
    atWord t (cell m) = atWord s (cell m)

theorem serial_ne {c k m : ℕ} (hi : i < 2049) (hj : j ≤ 45) (hc : c < i)
    (hk : k < 64) (hm : m < 64) :
    w (initial c j+256*k) ≠ w (initial i j+256*m) := by
  intro e
  have same := congrArg BitVec.toNat e
  simp only [w,initial,BitVec.toNat_ofNat] at same
  omega

theorem PrefixCells.test {m : ℕ} {p : Word} (prev : PrefixCells h d j n i s u) :
    target u j m p ↔ target s j m p := by
  rw [target,prev.want,prev.guard]
  rfl

theorem PrefixCells.step (prev : PrefixCells h d j n i s u)
    (way : ColumnWay h d j i n u t) (hi : i < 2049) (hj : j ≤ 45) (hn : n < 64)
    (pad : s.getMem 4112 = 0) : PrefixCells h d j n (i+1) s t := by
  have zero := (prev.frame 4112 (by decide)).trans pad
  obtain ⟨cur,free⟩ := way.result hi zero prev.input
  refine ⟨prev.frame.trans way.frame,way.want.trans prev.want,way.guard.trans prev.guard,
    ⟨fun _ => way.radix prev.input,by rw [way.guard]; exact prev.input.seed,
      by rw [way.want]; exact prev.input.skip⟩,?_,?_,?_⟩
  · intro c hc
    exact (way.preserve hi zero hc (.inr rfl)).trans (prev.src c hc)
  · intro c hc
    by_cases last : c = i
    · subst c
      have same : labelPair u j i = labelPair s j i := by
        unfold labelPair
        rw [prev.src _ (Nat.mod_lt _ (by decide)),prev.src _ (Nat.mod_lt _ (by decide))]
      constructor
      · intro z
        have eq := cur.parent (prev.guard.trans z)
        rw [same,prev.frame 4096 (by decide)] at eq
        exact eq
      · intro nz
        obtain ⟨v,p,out⟩ := cur.fresh (fun e => nz (prev.guard.symm.trans e))
        rw [prev.frame 4096 (by decide)] at out
        exact ⟨v,⟨p.port,p.base,prev.frame.trans p.frame⟩,out⟩
      · intro m hm k hk hit
        have eq := cur.read m hm k hk (prev.test.mpr hit)
        rw [prev.frame 4096 (by decide),capRad,prev.guard] at eq
        exact eq
      · intro X parent fresh follows m hm k hk hit
        refine cur.paint X ?_ ?_ ?_ m hm k hk (prev.test.mpr hit)
        · intro z
          rw [prev.frame 4096 (by decide),same]
          exact parent (prev.guard.symm.trans z)
        · intro nz v port
          exact fresh (fun e => nz (prev.guard.trans e)) v
            ⟨port.port,port.base,prev.frame.trans port.frame⟩
        · have rad : capRad u n = capRad s n := by
            funext q
            rw [capRad,capRad,prev.guard]
          rw [prev.frame 4096 (by decide),rad]
          exact follows
    · have lt : c < i := by omega
      have old := prev.data c lt
      have same := way.preserve hi zero (lt.trans hi) (.inl ⟨rfl,lt⟩)
      constructor
      · intro z
        exact (old.parent z).trans same.symm
      · intro nz
        obtain ⟨v,p,out⟩ := old.fresh nz
        exact ⟨v,p,out.trans same.symm⟩
      · intro m hm k hk hit
        have unchanged : atWord t (cell m) = atWord u (cell m) := by
          apply free m hm
          intro r hr yes
          exact serial_ne hi hj lt (hk.trans_lt hn) (hr.trans_lt hn)
            (target.tag_unique hit (prev.test.mp yes))
        rw [unchanged,same]
        exact old.read m hm k hk hit
      · intro X parent fresh follows m hm k hk hit
        have unchanged : atWord t (cell m) = atWord u (cell m) := by
          apply free m hm
          intro r hr yes
          exact serial_ne hi hj lt (hk.trans_lt hn) (hr.trans_lt hn)
            (target.tag_unique hit (prev.test.mp yes))
        rw [unchanged]
        exact old.paint X parent fresh follows m hm k hk hit
  · intro m hm no
    exact (free m hm (fun k hk yes => no i (by omega) k hk (prev.test.mp yes))).trans
      (prev.keep m hm (fun c hc => no c (by omega)))

theorem Line.cells (line : Line h d j n s i t) (hi : i ≤ 2049) (hj : j ≤ 45)
    (hn : n < 64) (pad : s.getMem 4112 = 0) (cond : ColumnInput d j s) :
    PrefixCells h d j n i s t := by
  induction line with
  | zero =>
    exact ⟨fun _ _ => rfl,rfl,rfl,cond,fun _ _ => rfl,fun _ e => (Nat.not_lt_zero _ e).elim,
      fun _ _ _ => rfl⟩
  | succ prev way ih => exact (ih (by omega)).step way (by omega) hj hn pad

#print axioms serial_ne
#print axioms PrefixCells.test
#print axioms PrefixCells.step
#print axioms Line.cells
end Alias29.U2752.Signer.Scan.RingRows.Twin
