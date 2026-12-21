import Uniform2754LatePrefixRankPrice
import Alias29ContactsPairRequire
import Alias29ContactsScale

/-! Separate rank words across blocks, preserving every joint comparison
within a block and the shared target for that block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset Reentry.Paired Paths
open scoped Classical
noncomputable section
variable {n : ℕ}

def rowAt (b : Fin 11) (z : Ranks (Fin n)) : Row (Fin n) b := (z.1 b,z.2 b)

theorem rankProduct (B : Finset (Fin 11)) (f : (b : Fin 11) → Row (Fin n) b → ℚ) :
    avg (fun z => ∏ b ∈ B, f b (rowAt b z)) = ∏ b ∈ B, avg (f b) := by
  let : Nonempty (Ranks (Fin n)) :=
    ⟨fun b _ => ⟨0,(Paths.limits b.val).1⟩,fun b => ⟨0,(Paths.limits b.val).1⟩⟩
  induction B using Finset.induction_on with
  | empty => simp only [prod_empty,avgConst]
  | @insert b B out ih =>
    have part (u : Row (Fin n) b) (z : Ranks (Fin n)) :
        (∏ c ∈ insert b B, f c (rowAt c (put b u z))) =
          f b u * ∏ c ∈ B, f c (rowAt c z) := by
      rw [prod_insert out]
      have same : rowAt b (put b u z) = u := by simp [rowAt,put]
      rw [same]
      congr 1
      apply prod_congr rfl
      intro c hc
      have ne : c ≠ b := fun e => out (e ▸ hc)
      simp only [rowAt,put,Function.update_of_ne ne]
    rw [Paired.expand b (fun z => ∏ c ∈ insert b B, f c (rowAt c z)),prod_insert out]
    simp_rw [part,avgTimes,ih]
    unfold avg
    rw [←sum_mul,div_mul_eq_mul_div]

theorem rankEvents (B : Finset (Fin 11)) (P : (b : Fin 11) → Row (Fin n) b → Prop) :
    probability (fun z => ∀ b ∈ B, P b (rowAt b z)) = ∏ b ∈ B, probability (P b) := by
  have point (z : Ranks (Fin n)) :
      Masks.ind (∀ b ∈ B, P b (rowAt b z)) = ∏ b ∈ B, Masks.ind (P b (rowAt b z)) := by
    by_cases all : ∀ b ∈ B, P b (rowAt b z)
    · rw [Masks.ind,if_pos all]
      exact (prod_eq_one (fun b hb => if_pos (all b hb))).symm
    · rw [Masks.ind,if_neg all]
      push Not at all
      obtain ⟨b,hb,miss⟩ := all
      exact (prod_eq_zero hb (if_neg miss)).symm
  unfold probability
  simp_rw [point]
  exact rankProduct B (fun b u => Masks.ind (P b u))

open Alive.RankMask

def blockEvent (b : Fin 11) (m : Fin n → Finset (Fin 4)) (R E : Finset (Fin 4))
    (u : Row (Fin n) b) :=
  accepts (covered (digitTest b.val) m u.2 u.1) R E

theorem jointPrice (B : Finset (Fin 11)) (m : Fin 11 → Fin n → Finset (Fin 4))
    (R E : Fin 11 → Finset (Fin 4)) :
    probability (fun z => ∀ b ∈ B, blockEvent b (m b) (R b) (E b) (rowAt b z)) =
      ∏ b ∈ B, price (digitTest b.val) (m b) (R b) (E b) := by
  rw [rankEvents B (fun b => blockEvent b (m b) (R b) (E b))]
  apply prod_congr rfl
  intro b _
  rw [price_eq]
  unfold probability
  rw [avgProd]
  unfold avg
  simp only [←sum_div]
  rw [sum_comm,div_div,div_div,mul_comm (Fintype.card _ : ℚ)]
  rfl

#print axioms jointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
