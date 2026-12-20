import Uniform2754IncompletePathJoined
import Uniform2754IncompletePathChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
namespace PathBill
open _root_.Uniform2754.IncompletePhase _root_.Uniform2754.IncompletePath
variable {k : Fin 3}

def SendRates (n : ℕ) :=
  ∀ i < 44, 0 < (send (i+1)).2 ∧
    ∀ j : Fin n, probability (compareAt i j) ≤ val (send (i+1))

theorem factorEq {r h : ℕ} (pos : 0 < (send r).2) :
    val (factor n r h) = ((tgt n r (2^h) : ℚ) + n * val (send r)) / 2^h := by
  unfold val factor
  dsimp only
  push_cast
  have z : (0:ℚ) < (send r).2 := by exact_mod_cast pos
  field_simp
  ring

theorem advance (cap : LocalCap n) (ranks : SendRates n) : Advance k n := by
  intro a l lo p short stop fresh P m
  let i := a+l-1
  have next : i+1 = a+l := by unfold i; omega
  have le : a ≤ i := by omega
  have hi : i < 44 := by omega
  have free : used a ≤ i/4 := fresh
  have time : i+1-a = l := by omega
  obtain ⟨pos,fee⟩ := ranks i hi
  let test : Option (Fin n) → Sample n → Prop
    | none => fun z => P z ∧ joins k i z
    | some j => fun z => (P z ∧ aligned k i j z) ∧ Event.digits z.2 i ≤ Event.digits (z.1 j) i
  let price : Option (Fin n) → ℚ
    | none => probability P * ((tgt n (i+1) (2^l) : ℚ) / 2^l)
    | some _ => probability P * (1/2^l) * val (send (i+1))
  refine (bucketUnion _ univ test price ?_ ?_).trans ?_
  · intro z h
    rcases h.2 i le (by omega) with join|⟨j,eq,cmp⟩
    · exact ⟨none,mem_univ _,h.1,join⟩
    exact ⟨some j,mem_univ _,⟨h.1,eq⟩,cmp⟩
  · intro u _
    cases u with
    | none => simpa only [test,price,time] using m.joinPrice cap lo le hi (by omega) free
    | some j =>
      simp only [test,price,m.separate free j]
      have q := m.align le hi (by omega) j
      rw [time] at q
      exact mul_le_mul q (fee j) (probNN _) (mul_nonneg (probNN _) (by positivity))
  rw [Fintype.sum_option,←next,factorEq pos]
  simp only [price,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms advance
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
