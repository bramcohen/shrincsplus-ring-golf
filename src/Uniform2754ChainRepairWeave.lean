import Uniform2754ChainRepairTailRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paths
variable {v : DrawRanks n} {T : Finset (Fin n)} {R : Paired.Ranks ↥T}

theorem revisedDigit (x : Rank) (y : Vector11) (h : s<36) : digit (revise x y) s=digit x s := by
  simp only [digit,revise,Equiv.apply_symm_apply,Paths.ordinary,dif_pos (by omega : s/4<11),
    weave,if_pos (by omega : s/4<9)]

theorem menuSame (q z : ℕ) (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) (l : s≤32) :
    menu q z s (switchRanks T v R) A Y=menu q z s v A Y := by
  have e (i : Fin n) (d : Fin 4) :
      digit ((switchRanks T v R).2 i) (s+d.val)=digit (v.2 i) (s+d.val) := by
    unfold switchRanks; dsimp
    split
    · exact revisedDigit _ _ (by omega)
    rfl
  have p (d : Fin 4) : digit (switchRanks T v R).1 (s+d.val)=digit v.1 (s+d.val) :=
    revisedDigit _ _ (by omega)
  have eq (r : Fin n → Run) : holes s (switchRanks T v R) A r=holes s v A r := by
    unfold holes
    apply List.filter_congr
    intro d _
    simp only [e,p]
    <;> rfl
  unfold menu
  simp_rw [eq]

theorem revisedLate (x : Rank) (y : Vector11) (h : 36 ≤ s) :
    digit (revise x y) s=Paths.ordinary y s := by
  simp only [digit,revise,Equiv.apply_symm_apply,Paths.ordinary]
  split
  · simp only [weave,if_neg (by omega : ¬s/4<9)]
  rfl

theorem paidSame (r : ↥T → Run) (d : Fin 8) :
    paid8 r (ordinaryRanks (switchRanks T v R) T) d=paid8 r R d := by
  have e (i : ↥T) : stripDigits (ordinaryRanks (switchRanks T v R) T).1 i (36+d.val)=
      stripDigits R.1 i (36+d.val) := by
    change digit ((switchRanks T v R).2 i.val) (36+d.val) = Paths.ordinary (vectorAt R i) (36+d.val)
    simp only [switchRanks,dif_pos i.property]
    exact revisedLate _ _ (by omega)
  have p : Paths.ordinary (ordinaryRanks (switchRanks T v R) T).2 (36+d.val)=
      Paths.ordinary R.2 (36+d.val) := revisedLate _ _ (by omega)
  simp only [paid8,e,p]

theorem sizeSame (k : Bundle8 ↥T) :
    size8 (ordinaryRanks (switchRanks T v R) T) k = size8 R k := by
  simp only [size8,shapes8,paidSame]
#print axioms sizeSame
#print axioms menuSame
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

