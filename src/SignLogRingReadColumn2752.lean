import SignLogRingReadBuffers2752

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
  fresh : s.getReg .x31 ≠ 0 → ∃ v, SeedPort s v i j ∧
    closeAt h (s.getMem 4096) (w (initial i j)) 135 n (seedRegs h v) = labelAt t j i
  read : ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (initial i j+256*k)) →
    closeAt h (s.getMem 4096) (w (initial i j)) (capRad s n k) k (atWord t (cell m)) =
      labelAt t j i
  paint : ∀ X : ℕ → Node,
    (s.getReg .x31 = 0 →
      Unary.decode (h (pairQuery (s.getMem 4096) (w (initial i j+256*n))
        (labelPair s j i).1 (labelPair s j i).2)) 131 = X n) →
    (s.getReg .x31 ≠ 0 → ∀ v, SeedPort s v i j → seedRegs h v = X n) →
    Follows h (s.getMem 4096) (initial i j) n (capRad s n) X →
    ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (initial i j+256*k)) →
      atWord t (cell m) = X k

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
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro zero
    have final := run.endValue
    rw [f.mem 4096 (by decide),start.rad zero,cond.pair zero,closePlain,
      start.parent way.site pad zero (cond.pair zero)] at final
    exact final.trans (saveRead site).symm
  · intro nz
    obtain ⟨v,port,out⟩ := start.fresh nz
    have final := run.endValue
    rw [f.mem 4096 (by decide),start.seed nz,out] at final
    exact ⟨v,port,final.trans (saveRead site).symm⟩
  · intro m hm k hk hit
    have rad : stepRadix a n k = capRad s n k := by
      by_cases zero : s.getReg .x31 = 0
      · simp [stepRadix,capRad,zero,start.rad zero,cond.pair zero]
      · simp [stepRadix,capRad,zero,start.seed zero]
    have endAt := run.read m hm k hk ((target.move f).mpr hit)
    rw [f.mem 4096 (by decide),rad] at endAt
    rw [savedCell site hi hm]
    exact endAt.trans (saveRead site).symm
  · intro X parent fresh follows m hm k hk hit
    have rad : stepRadix a n = capRad s n := by
      funext q
      by_cases zero : s.getReg .x31 = 0
      · simp [stepRadix,capRad,zero,start.rad zero,cond.pair zero]
      · simp [stepRadix,capRad,zero,start.seed zero]
    rw [savedCell site hi hm]
    refine run.paint X ?_ ?_ m hm k hk ((target.move f).mpr hit)
    · by_cases zero : s.getReg .x31 = 0
      · exact (start.parent way.site pad zero (cond.pair zero)).trans (parent zero)
      · obtain ⟨v,port,out⟩ := start.fresh zero
        exact out.trans (fresh zero v port)
    · rw [f.mem 4096 (by decide),rad]
      exact follows
  · intro m hm no
    exact (savedCell site hi hm).trans ((run.keep m hm
      (fun k hk hit => no k hk ((target.move f).mp hit))).trans (offCell start.off m hm))

#print axioms ColumnStart.parent
#print axioms ColumnWay.result
end Alias29.U2752.Signer.Scan.RingRows.Twin
