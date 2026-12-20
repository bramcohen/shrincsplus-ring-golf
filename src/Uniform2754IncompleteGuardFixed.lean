import Uniform2754IncompleteGuardAssignment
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
namespace GuardTile
open _root_.Uniform2754.IncompleteRows (Row Roots lowerNode upperNode)

theorem poolNN (s : Finset (Fin n)) : 0 ≤ pool (↥s) := by
  rw [←poolBill]
  exact sum_nonneg fun y _ => billNN y

theorem endpointAt (A : Row t) (s : Finset (Fin n)) (small : s.card ≤ 4) {r : ℕ} (le : r ≤ s.card)
    (e : ℕ) :
    (endpoint A 44 r e s.card : ℚ) =
      pool (↥s) * scale (_root_.Uniform2754.IncompleteRows.price A.roots (t+22-44) e 0) s.card r := by
  simpa only [Fintype.card_coe] using
    endpointEq (H:=↥s) A r e (by simpa) (by simpa)

theorem fixed44 (A : Row t) (k : Fin 3) (n : ℕ) (ht : t ≤ 28) (checked : Checked A.roots) :
    FixedSets A k n 44 := by
  apply guardFixed
  intro u ne s hs small
  have sub := containsMarks hs
  have le := card_le_card sub
  have ax := assignment A.roots k ht sub
  dsimp only
  split
  · rename_i z
    apply (NNRat.cast_le (K:=ℚ)).mp
    rw [endpointAt A s small le]
    refine ax.trans (le_of_eq ?_)
    rw [z]
    simp [charge,scale,_root_.Uniform2754.IncompleteRows.price]
  rename_i nz
  have lo : 2 ≤ u.card := by omega
  have hi : u.card ≤ 4 := le.trans small
  let l := lowerNode u.card
  let b := upperNode u.card
  let w := 8*(u.card-1)-u.card*l
  let m := u.card*(b-l)
  have fit : w ≤ m := by
    unfold w m l b lowerNode upperNode
    split_ifs <;> omega
  have sc := scales A.roots checked (by omega : t+22-44 ≤ 6) lo hi s.card
  apply (NNRat.cast_le (K:=ℚ)).mp
  simp only [NNRat.cast_pow,NNRat.cast_mul,endpointAt A s small le]
  refine (pow_le_pow_left₀ (by positivity) ax m).trans ?_
  rw [mul_pow,mul_pow,mul_pow,mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel fit]
  exact mul_le_mul_of_nonneg_left sc (pow_nonneg (poolNN s) m)

theorem role44 (A : Row t) (k : Fin 3) (ht : t ≤ 28) (hi : n ≤ 28) (checked : Checked A.roots) :
    RoleBound A k n 44 :=
  rolesFromSets A k 44 hi (fixed44 A k n ht checked)

#print axioms role44
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
