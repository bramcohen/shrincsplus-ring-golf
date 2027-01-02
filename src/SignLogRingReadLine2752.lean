import SignLogRingReadBuffers2752

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.Unary (Node)
open Alias29.U2752.Verifier
set_option autoImplicit false
variable {s t u v : MachineState} {h : Hash} {b n j i d : ℕ}

set_option maxHeartbeats 2800000
set_option maxRecDepth 22000

def capRad (s : MachineState) (n k : ℕ) : Word :=
  if k = n ∧ s.getReg .x31 ≠ 0 then 135 else 131

def labelPair (s : MachineState) (j i : ℕ) :=
  (labelAt s (j+1) (2*i%2049),labelAt s (j+1) ((2*i+1)%2049))

def parentAt (h : Hash) (hd : Word) (j i n : ℕ) (p : Node × Node) :=
  Unary.ordinary h hd (w (initial i j)) n
    (Unary.decode (h (pairQuery hd (w (initial i j+256*n)) p.1 p.2)) 131)

structure Computed (h : Hash) (s t : MachineState) (j i n : ℕ) : Prop where
  parent : s.getReg .x31 = 0 →
    parentAt h (s.getMem 4096) j i n (labelPair s j i) = labelAt t j i
  read : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (initial i j+256*k)) →
    closeAt h (s.getMem 4096) (w (initial i j)) (capRad s n k) k (atWord t (cell m)) =
      labelAt t j i

theorem ColumnStart.parent {a : MachineState} (start : ColumnStart h s a i j n)
    (site : Site d j i n s) (pad : s.getMem 4112 = 0)
    (zero : s.getReg .x31 = 0) (rad : s.getReg .x3 = 131) :
    regs a = Unary.decode
      (h (pairQuery (s.getMem 4096) (w (initial i j+256*n))
        (labelPair s j i).1 (labelPair s j i).2)) 131 := by
  obtain ⟨v,gather,tag,read⟩ := start.pair zero
  have mem : v.mem = s.mem := gather.mem
  have header : v.getMem 4096 = s.getMem 4096 := congrFun mem _
  have same : v.getReg .x3 = s.getReg .x3 := gather.radix
  have base : (enter.res.toState s).getReg .x19 = w (buffer (j+1)) := site.src
  have l : regs v = (labelPair s j i).1 := by
    rw [regs,gather.r13,gather.r14,gather.r15,base]
    rfl
  have r : extraRegs v = (labelPair s j i).2 := by
    rw [extraRegs,gather.r16,gather.r17,gather.r18,base]
    rfl
  rw [read ((congrFun mem _).trans pad),header,same,tag,l,r,rad]

theorem ColumnWay.result (way : ColumnWay h d j i n s t) (hi : i < 2049)
    (pad : s.getMem 4112 = 0) (cond : ColumnInput d j s) :
    Computed h s t j i n ∧
    ∀ m, m ≤ 46 → (∀ k, k ≤ n → ¬ target s j m (w (initial i j+256*k))) →
      atWord t (cell m) = atWord s (cell m) := by
  obtain ⟨a,e,start,f,l,rfl,path⟩ := way.steps
  have site := way.site.keep (f.trans l)
  have run := path pad
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro zero
    have final := run.endValue
    rw [f.mem 4096 (by decide),start.rad zero,cond.pair zero,closePlain,
      start.parent way.site pad zero (cond.pair zero)] at final
    exact final.trans (saveRead site).symm
  · intro m hm k hk hit
    have rad : stepRadix a n k = capRad s n k := by
      by_cases zero : s.getReg .x31 = 0
      · simp [stepRadix,capRad,zero,start.rad zero,cond.pair zero]
      · simp [stepRadix,capRad,zero,start.seed zero]
    have endAt := run.read m hm k hk ((target.move f).mpr hit)
    rw [f.mem 4096 (by decide),rad] at endAt
    rw [savedCell site hi hm]
    exact endAt.trans (saveRead site).symm
  · intro m hm no
    exact (savedCell site hi hm).trans ((run.keep m hm
      (fun k hk hit => no k hk ((target.move f).mp hit))).trans (offCell start.off m hm))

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
      · intro m hm k hk hit
        have eq := cur.read m hm k hk (prev.test.mpr hit)
        rw [prev.frame 4096 (by decide),capRad,prev.guard] at eq
        exact eq
    · have lt : c < i := by omega
      have old := prev.data c lt
      have same := way.preserve hi zero (lt.trans hi) (.inl ⟨rfl,lt⟩)
      constructor
      · intro z
        exact (old.parent z).trans same.symm
      · intro m hm k hk hit
        have unchanged : atWord t (cell m) = atWord u (cell m) := by
          apply free m hm
          intro r hr yes
          exact serial_ne hi hj lt (hk.trans_lt hn) (hr.trans_lt hn)
            (target.tag_unique hit (prev.test.mp yes))
        rw [unchanged,same]
        exact old.read m hm k hk hit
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

end Alias29.U2752.Signer.Scan.RingRows.Twin
