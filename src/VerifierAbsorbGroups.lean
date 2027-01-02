import VerifierAbsorbNext

/-! Run the three consecutive groups. The only work between them
is the pair extension and the increment of the next digit limit. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

def total (l : Fin 4) (v : Draw.Entry l.val) := ∑ i : Fin 9, digit l v i

def allEnds (h : Hash) (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val) (ys : Ends) :=
  let a := ends h s l v .first ys 4
  let b := ends h s l v .middle a 2
  ends h s l v .last b 3

/-- The original plain endpoints, the path cursor, the sibling
words and the rank tables are outside the three write regions. -/
def Preserved (u z : MachineState) (l : Fin 4) :=
  ∀ p : Word, p.toNat < 4096 ∨ 4192 ≤ p.toNat →
    p.toNat < 5648 + 16*index l 0 ∨ 5648 + 16*index l 9 ≤ p.toNat →
    p.toNat < 13824 ∨ 14544 ≤ p.toNat → z.getMem p = u.getMem p

variable {s u z : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {ys : Ends}

theorem Frame.preserves {j k : Nat} (a : Frame u z l j k) (hi : k ≤ 9) :
    Preserved u z l := by
  intro p w e b
  apply a.mem p (.outside w b)
  unfold index at e ⊢
  omega

theorem sum (l : Fin 4) (v : Draw.Entry l.val) :
    calls l v .first 4 + calls l v .middle 2 + calls l v .last 3 = total l v := by
  have eq : total l v = ∑ j ∈ Finset.range 9, count l v j := by
    rw [total,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [count,dif_pos i.isLt]
  rw [eq,show 9 = 4+2+3 by rfl,Finset.sum_range_add,Finset.sum_range_add]
  simp only [calls,Tier.head,Fin.val_zero,Nat.zero_add]
  rfl

attribute [local irreducible] ends image Riscv.execute

theorem groups (a : Live s u l v .first 0 ys) (h : Hash) :
    ∃ z, Live s z l v .last 9 (allEnds h s l v ys) ∧ Preserved u z l ∧
      Trace h u z 546 (total l v) := by
  obtain ⟨r,f₁,b,t₁⟩ := run a h
  obtain ⟨q,e₁,c,m₁⟩ := extend .afterFour b
  obtain ⟨w,f₂,d,t₂⟩ := run c h
  obtain ⟨p,e₂,e,m₂⟩ := extend .afterSix d
  obtain ⟨z,f₃,out,t₃⟩ := run e h
  refine ⟨z,out,?_,?_⟩
  · intro x w₀ w₁ w₂
    rw [f₃.preserves (by decide) x w₀ w₁ w₂,m₂ x w₂,
      f₂.preserves (by decide) x w₀ w₁ w₂,m₁ x w₂,f₁.preserves (by decide) x w₀ w₁ w₂]
  · rw [← sum l v]
    exact (((t₁.trans (Trace.steps e₁ h)).trans t₂).trans (Trace.steps e₂ h)).trans t₃

end Alias29.U2752.Verifier.Absorb
