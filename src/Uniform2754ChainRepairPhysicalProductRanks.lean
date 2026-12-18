import Uniform2754ChainRepairPass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open Paired Paths

abbrev Leftovers (n : ℕ) := Fin 255 × (Fin n → Fin 255)

def readRanks (n : ℕ) : DrawRanks n ≃ Ranks (Fin n) × Leftovers n where
  toFun v := ((fun i j => (splitRanks (v.2 j)).1 i,(splitRanks v.1).1),
    ( (splitRanks v.1).2,fun j => (splitRanks (v.2 j)).2))
  invFun p := (splitRanks.symm (p.1.2,p.2.1),
    fun j => splitRanks.symm ((fun i => p.1.1 i j),p.2.2 j))
  left_inv v := by simp
  right_inv p := by simp

theorem averageRanks (F : Ranks (Fin n) → ℚ) :
    avg (fun v => F ((readRanks n v).1)) = avg F := by
  have e := avgCongr (readRanks n).symm (fun x => F x.1)
  rw [avgProd] at e
  simp only [avgConst,Equiv.symm_symm] at e
  exact e.symm

def rankRow (R : Ranks (Fin n)) (j : Fin 11) : Paired.Row (Fin n) j := (R.1 j,R.2 j)

def productTest (f : ∀ j : Fin 11,Paired.Row (Fin n) j → ℚ)
    (R : Ranks (Fin n)) (J : Finset (Fin 11)) := ∏ j∈J,f j (rankRow R j)

theorem productMean (f : ∀ j : Fin 11,Paired.Row (Fin n) j → ℚ) (J : Finset (Fin 11)) :
    avg (fun R => productTest f R J) = ∏ j∈J,avg (f j) := by
  let _ : Nonempty (Ranks (Fin n)) :=
    ⟨(fun i _ => ⟨0,(Paths.limits i.val).1⟩,fun i => ⟨0,(Paths.limits i.val).1⟩)⟩
  induction J using Finset.induction_on with
  | empty => simp [productTest,avgConst]
  | @insert i J hi ih =>
    have eq (z : Paired.Row (Fin n) i) (R : Ranks (Fin n)) :
        productTest f (put i z R) (insert i J) = f i z * productTest f R J := by
      unfold productTest
      rw [prod_insert hi]
      have k : rankRow (put i z R) i=z := by simp [rankRow,put]
      rw [k]
      apply congrArg (f i z * ·)
      refine prod_congr rfl fun j hj => ?_
      have ne : j≠i := by rintro rfl;contradiction
      simp [rankRow,put,ne]
    rw [Paired.expand i,prod_insert hi]
    simp_rw [eq,avgTimes,ih,avgRight]

#print axioms productMean
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

