import RankProductStep

/-! §3.4. Run the split scan for any two tables and any residual.
The selected left sum counts skipped products. A hit before the final
bucket includes one more product test. Only valid ranks are guaranteed
a positive divisor for the following division. -/

namespace Alias29.U2752.RankProduct
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Rank.WordScan
open Uniform2752.Rank (left right words)
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false

/-- Three instructions to enter, two for the final gate and four to
return the indices. Every skipped bucket contributes a gate, test and
subtraction. A hit contributes the test but skips the subtraction. -/
def instructions (v i : W) := 9 + 12*i.toNat + if i = v then 0 else 6
def cycles (v i : W) := 9 + 18*i.toNat + if i = v then 0 else 12

theorem bound {i v : W} (h : i ≤ v) : cycles v i ≤ 9 + 18*v.toNat := by
  have := BitVec.le_def.mp h
  unfold cycles
  split
  · omega
  · rename_i ne
    have : i.toNat ≠ v.toNat := mt BitVec.eq_of_toNat_eq ne
    omega

variable {im : Image} {s t : MachineState} {a b k : Nat} {l r : Table} {v i : W} {z : Wide}

private theorem remaining (sum : i.toNat + k = v.toNat) : (v-i).toNat = k := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

/-- At the right load, three setup instructions and `i` subtractions
have already run. The loop includes the final four instructions. -/
private theorem loop (hc : CodeAt im s.pc code) (tab : Tables s a b l r)
    (small : v.toNat < 436) (pc : t.pc = s.pc + 52#64)
    (live : Live s t a b i k z) (sum : i.toNat + k = v.toNat) :
    let p := scan (product l r v) k i z
    ∃ u j c, Steps im t j c u ∧ Output s u v r p ∧ p.1 ≤ v ∧
      3 + 12*i.toNat + j = instructions v p.1 ∧ 3 + 18*i.toNat + c = cycles v p.1 := by
  induction k generalizing i t z with
  | zero =>
    have eq := remaining sum
    obtain ⟨u,load,upc,ulive,d⟩ := select hc tab live pc (by decide) eq
    obtain ⟨out,finish,res⟩ := done hc tab ulive (by simpa using upc) d (by omega) (by decide) eq
    rw [scan]
    have last : i = v := BitVec.eq_of_toNat_eq (by omega)
    refine ⟨_, _, _, load.trans finish, res, show i ≤ v from BitVec.le_def.mpr (by omega), ?_, ?_⟩
    · simp only [instructions,last,if_true]; omega
    · simp only [cycles,last,if_true]; omega
  | succ k ih =>
    have eq := remaining sum
    have ix : i.toNat < 436 := by omega
    obtain ⟨u,load,upc,ulive,d⟩ := select hc tab live pc (by omega) eq
    obtain ⟨m,test,mpc,out⟩ := check hc tab ulive (by simpa using upc) d ix
    have tried := load.trans test
    rw [scan]
    dsimp only
    by_cases hit : z < product l r v i
    · rw [if_pos hit] at mpc ⊢
      obtain ⟨_,finish,res⟩ := done hc tab out.toLive mpc out.divisor ix (by omega) eq
      have before : i ≠ v := by rintro rfl; omega
      refine ⟨_, _, _, tried.trans finish, res, show i ≤ v from BitVec.le_def.mpr (by omega), ?_, ?_⟩
      · simp only [instructions,if_neg before]; omega
      · simp only [cycles,if_neg before]; omega
    · rw [if_neg hit] at mpc ⊢
      obtain ⟨_,step,next,state⟩ := advance hc out mpc hit ix
      have inc := succ_index ix
      obtain ⟨_,j,c,rest,res,le,num,price⟩ :=
        ih (z := z - product l r v i) next state (by rw [inc]; omega)
      refine ⟨_, _, _, (tried.trans step).trans rest, res, le, ?_, ?_⟩
      · rw [← num]
        omega
      · rw [← price]
        omega

theorem run (hc : CodeAt im s.pc code) (tab : Tables s a b l r)
    (small : v.toNat < 436) (scaled : s.getReg .x6 = BitVec.ofNat 64 (8*v.toNat))
    (lower : s.getReg .x10 = lo z) (upper : s.getReg .x11 = hi z) :
    let p := choose l r v z
    ∃ u, Steps im s (instructions v p.1) (cycles v p.1) u ∧ Output s u v r p ∧
      p.1 ≤ v ∧ cycles v p.1 ≤ 9 + 18*v.toNat := by
  obtain ⟨t,prep,pc,live⟩ := start hc tab scaled lower upper
  obtain ⟨u,j,c,walk,res,le,num,price⟩ := loop hc tab small pc live (by simp)
  refine ⟨u, ?_, res, le, bound le⟩
  unfold choose
  rw [← num, ← price]
  exact prep.trans walk

/-- For actual split tables and an in-range rank the output registers
meet the one-word divisor and high-limb requirements of `divide_spec`. -/
theorem division {m n : Nat} {w : Digits (m+n)}
    (hl : Fits (left w)) (hr : Fits (right w))
    (small : v.toNat < 436) (valid : z.toNat < (words w v.toNat).card)
    (out : Output s t v (build (right w)).table
      (choose (build (left w)).table (build (right w)).table v z)) :
    (t.getReg .x11).toNat < (t.getReg .x12).toNat ∧ (t.getReg .x12).toNat < 2^58 := by
  obtain ⟨_,_,limit,inside⟩ := selected hl hr v z small valid
  rw [out.upper, out.divisor, (limbs _).2]
  refine ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr ?_, limit⟩
  rw [Nat.mul_comm _ (2^64)]
  exact inside.trans_le (Nat.mul_le_mul_right _ (hl.count _).le)

#print axioms bound
#print axioms run
#print axioms division
end Alias29.U2752.RankProduct
