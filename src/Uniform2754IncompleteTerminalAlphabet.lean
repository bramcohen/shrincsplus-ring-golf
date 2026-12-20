import Uniform2754IncompleteTerminalJoint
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteLaw
abbrev Tuple4 := _root_.Uniform2754.IncompleteLaw.Word

def unpack (a i : ℕ) : Tuple4 :=
  let v := _root_.Alias29.Alphabet.word a i
  (_root_.Alias29.Alphabet.digit v 0,_root_.Alias29.Alphabet.digit v 1,_root_.Alias29.Alphabet.digit v 2,_root_.Alias29.Alphabet.digit v 3)

def edge (S : Spec) (k : ℕ) := k*S.r/S.count

structure Matches (S : Spec) (a : ℕ) : Prop where
  positive : 0 < S.count
  block : ∀ k < S.count, ∀ j < uniformWt S.r S.count k,
    unpack a (edge S k+j) = S.word k

variable {S : Spec} {a : ℕ}

theorem Matches.prefix (ok : Matches S a) (F : Tuple4 → ℚ) (k : ℕ) (h : k ≤ S.count) :
    ∑ i ∈ range (edge S k), F (unpack a i) =
      ∑ j ∈ range k, (uniformWt S.r S.count j : ℚ) * F (S.word j) := by
  induction k with
  | zero => simp [edge]
  | succ k ih =>
    have le : edge S k ≤ edge S (k+1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ k))
    have eq : edge S (k+1) = edge S k + uniformWt S.r S.count k :=
      (Nat.add_sub_of_le le).symm
    rw [eq,sum_range_add,ih (by omega),sum_range_succ]
    congr 1
    rw [sum_congr rfl (g:=fun _ => F (S.word k))
      (fun j hj => by rw [ok.block k h j (mem_range.mp hj)]),sum_const,card_range,nsmul_eq_mul]

theorem Matches.mean (ok : Matches S a) (F : Tuple4 → ℚ) :
    avg (fun i : Fin S.r => F (unpack a i.val)) =
      ∑ j ∈ range S.count, (S.fee j : ℚ) * F (S.word j) := by
  have e := ok.prefix F S.count le_rfl
  rw [show edge S S.count = S.r from Nat.mul_div_cancel_left _ ok.positive] at e
  rw [avg,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i => F (unpack a i)),e,sum_div]
  apply sum_congr rfl
  intro j _
  simp only [Spec.fee,NNRat.cast_div,NNRat.cast_natCast]
  ring

theorem Matches.mask (ok : Matches S a) (j m : ℕ) :
    avg (fun i : Fin S.r => Masks.ind (cmpMask (S.word j) (unpack a i.val) = m)) =
      (S.comp j m : ℚ) := by
  rw [ok.mean (fun w => Masks.ind (cmpMask (S.word j) w = m))]
  simp only [Spec.comp,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  unfold Masks.ind
  split_ifs <;> simp [Spec.fee]

#print axioms Matches.mean
#print axioms Matches.mask
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
