import RankProductScan
import VerificationUnrank

/-! §3.4. Feed the selected registers into the remaining pure decoder.
Only the product scan is charged here. The caller still supplies the
tables and entry registers. The actual verifier also needs instruction
proofs for the division and both half decoders. -/

namespace Alias29.U2752.RankProduct
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (layer newNX newV unrank)
open Uniform2752.Rank (left right)
open Uniform2752.Rank.WordScan
open Uniform2753.CountScreen (Digits)
open VerifyPlan (candidate)
open RankTests (scaled)
set_option autoImplicit false

variable {m n k : Nat} {s u : MachineState} {v : W} {z : Wide}

def widths (e : m+n = k) (w : Digits k) : Digits (m+n) := fun j => w (Fin.cast e j)

/-- Read all five registers at the scan exit. The quotient and both
calls of `build.run` are specifications for the subsequent instructions. -/
def resume (e : m+n = k) (w : Digits k) (t : MachineState) : Values k := by
  subst k
  let qr := quotient (t.getReg .x11 ++ t.getReg .x10) (t.getReg .x12)
  exact Fin.append ((build (left w)).run (t.getReg .x13) qr.1)
    ((build (right w)).run (t.getReg .x14) qr.2)

theorem resume_eq (e : m+n = k) (w : Digits k)
    (out : let l := (build (left (widths e w))).table
           let r := (build (right (widths e w))).table
           Output s u v r (choose l r v z)) :
    resume e w u = runAt e w v z := by
  subst k
  let p := choose (build (left w)).table (build (right w)).table v z
  have join : (u.getReg .x11 ++ u.getReg .x10) = p.2 := by
    rw [out.upper, out.lower]
    change (hi p.2 ++ lo p.2) = p.2
    rw [hi, lo, BitVec.setWidth_eq_extractLsb' (by decide)]
    exact BitVec.extractLsb'_append_extractLsb'
  unfold resume
  rw [join, out.divisor, out.left, out.right]
  rfl

theorem halves (k : Nat) : (k+1)/2 + k/2 = k := by omega

def allowance (j : Fin 4) := 9 + 18*newV j.val

theorem costs : [0,1,2,3].map allowance = [7839,7137,7821,7155] := by decide +kernel

/-- Each layer uses the two actual split tables at its own digit widths,
including the clipped first position of HT3. No screening premise. -/
theorem forLayer {im : Image} {a b : Nat} (j : Fin 4) (rank : BitVec 112)
    (valid : rank.toNat < newNX j.val)
    (hc : CodeAt im s.pc code)
    (tab : let w := widths (halves _) (layer j.val).widths
           Tables s a b (build (left w)).table (build (right w)).table)
    (scale : s.getReg .x6 = scaled candidate j)
    (lower : s.getReg .x10 = lo (rank.setWidth 128))
    (upper : s.getReg .x11 = hi (rank.setWidth 128)) :
    ∃ u steps price, Steps im s steps price u ∧ Frame s u ∧ u.pc = s.pc + 76#64 ∧
      price ≤ allowance j ∧
      unpack (resume (halves _) (layer j.val).widths u) = unrank (layer j.val) rank.toNat := by
  let target := scaled candidate j >>> 3
  have count : target.toNat = newV j.val := (Unrank.target j).1
  have x6 : s.getReg .x6 = BitVec.ofNat 64 (8*target.toNat) := by
    rw [scale,count]
    fin_cases j <;> rfl
  obtain ⟨u,steps,out,_,price⟩ := RankProduct.run hc tab
    (count.trans_lt (Unrank.target j).2) x6 lower upper
  refine ⟨u,_,_,steps,out.toFrame,out.pc,?_,?_⟩
  · rw [count] at price
    exact price
  · rw [resume_eq _ _ out, ← Unrank.decode_eq j _ rfl rank valid, Unrank.decode,
      Unrank.widths_eq]
    rfl

#print axioms resume_eq
#print axioms costs
#print axioms forLayer
end Alias29.U2752.RankProduct
