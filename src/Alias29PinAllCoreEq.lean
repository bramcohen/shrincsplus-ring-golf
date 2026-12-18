import Alias29PinAllTiles
import Alias29PinAllCore
import Alias29ContactsPairProjectFast
import Alias29FastValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
open _root_.Alias29 _root_.Alias29.CDF
set_option maxHeartbeats 7000000
set_option maxRecDepth 19000
abbrev RowCount4 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def formula4 (fn : RowCount4) (b x y z w : Nat) :=
  let n := Paths.cap b+1
  (8 * ((if n ≤ x then fn b n n n n else 0)) + (
    4 * ((if n ≤ y then fn b x n n n else 0)) + (
    2 * ((if n ≤ z then fn b x y n n else 0)) + (
    1 * ((if n ≤ w then fn b x y z n else 0)) + (
    0)))),
   1 * (fn b x y z w),
   8 * ((if n ≤ x then fn b n n n n else 0)) + (
    8 * ((if n ≤ y then fn b n n n n else 0)) + (
    8 * ((if n ≤ z then fn b n n n n else 0)) + (
    8 * ((if n ≤ w then fn b n n n n else 0)) + (
    8 * (fn b x n n n) + (
    8 * (fn b n y n n) + (
    8 * (fn b n n z n) + (
    8 * (fn b n n n w) + (
    4 * ((if n ≤ y then fn b n n n n else 0)) + (
    2 * ((if n ≤ z then fn b n y n n else 0)) + (
    1 * ((if n ≤ w then fn b n y z n else 0)) + (
    4 * ((if n ≤ z then fn b n n n n else 0)) + (
    2 * ((if n ≤ w then fn b n n z n else 0)) + (
    4 * ((if n ≤ w then fn b n n n n else 0)) + (
    0)))))))))))))),
   1 * (fn b n y z w) + (
    2 * (fn b n n z w) + (
    4 * (fn b n n n w) + (
    8 * (fn b n n n n) + (
    0)))))
def pieceModel4 (fn : RowCount4) (b x y z w : ℕ) :=
  let f := fun r : Run => slots8 r * abstractRow fn b 1 x y z w {r.atom 1 with copies := 1,stay := 0}
  ((still4.map f).sum,f (.initial 4),(new4.map f).sum,(thru4.map f).sum)
theorem formulaOk4 (fn : RowCount4) (b x y z w : ℕ) :
    formula4 fn b x y z w=pieceModel4 fn b x y z w := by
  simp only [pieceModel4,still4,thru4,new4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,abstractRow,mul_one,one_pow]
  rfl
theorem fastPieces4 (b x y z w : ℕ) :
    FastEnd.fields b x y z w = pieces4 b x y z w := by
  rw [show FastEnd.fields=formula4 FastRows.cnt by rfl,cntFast,formulaOk4]
  rfl
theorem fastDegree4 (b : ℕ) (t : Quad) :
    degree4 (markSlot b t)=FastEnd.degree b (t 0) (t 1) (t 2) (t 3) := by
  rw [degree4,card_eq_sum_ones,sum_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,markSlot,decide_eq_true_eq]
  rfl
theorem projAll4 (b : ℕ) : FastEnd.projectAll b=projectAll b := by
  rw [FastEnd.projectAll,accFast]
  rfl
theorem fastMass4 : FastEnd.fastMass=fastMass := by
  funext b x y z w
  simp only [FastEnd.fastMass,fastMass,projChunk,FastEnd.projChunk,projAll4]
theorem fastEq4 (k j : ℕ) (b : Fin 11) (d X : ℕ) :
    FastEnd.evaluate k j b.val d X = (compressed4 k j b d X:ℤ) := by
  simp only [FastEnd.evaluate,totalFast,fastMass4,compressed4,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  symm
  apply projectFast b.val (fun t m => if degree4 m=d then (eval4 k j b.val t X:ℤ) else 0)
    (FastEnd.fieldVal k j b.val d X)
  intro t h
  rw [fastDegree4,FastEnd.fieldVal,fastPieces4,piecesEq4 _ _ h]
  rfl
#print axioms fastEq4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
