import HeavyHeadDirect2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve.Large.Direct.Late

structure Three (T : Finset (List Arc)) : Prop where
  supported : ∀ b ∈ B.choices, b.1 ∈ T
  empty : ∀ b ∈ B.choices, b.2 = []
  size : ∀ b ∈ B.choices, (B.footprint b).card = 3

theorem three_count {T : Finset (List Arc)} (h : B.Three T) : B.choices.card ≤ T.card := by
  have inj : Set.InjOn Prod.fst (B.choices : Set PairKey) := by
    intro b hb c hc eq
    exact Prod.ext eq ((h.empty b hb).trans (h.empty c hc).symm)
  have sub : B.choices.image Prod.fst ⊆ T := by
    intro xs hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact h.supported b hb
  simpa only [card_image_of_injOn inj] using card_le_card sub

theorem three_pay {T : Finset (List Arc)} (h : B.Three T)
    {D : X → ℕ} {p : X → ℚ} {R : ℚ} (num : B.Numbered D) (cap : B.Quoted p R) :
    (∑ U ∈ (Head.model B.principal).Mon 0, Head.weight B.principal (clipped p D) U) ≤
      T.card * Model.falling R 2048 3 := by
  have le := B.ranked_sum num cap (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at le
  apply le.trans
  have eq (b : PairKey) (hb : b ∈ B.choices) :
      B.mass b * Model.falling R 2048 (B.footprint b).card = Model.falling R 2048 3 := by
    have unit : B.mass b = 1 := by
      change coefficient (cellsAt b.1) (B.cells b.1) b.2 = 1
      rw [h.empty b hb,coefficient]
    rw [unit,one_mul,h.size b hb]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast B.three_count h)
    (div_nonneg (prod_nonneg fun _ _ => le_max_right _ _) (by norm_num))

theorem three_heads {T : Finset (List Arc)} (h : B.Three T)
    {D : X → ℕ} {p : X → ℚ} {R : ℚ} (num : B.Numbered D) (cap : B.Quoted p R)
    (f : View) (x : X → Arc) (sites : B.Images f true x (fun _ => 1) univ)
    (budget : T.card * Model.falling R 2048 3 ≤ B.principal.H) :
    jointHeads B.principal (clipped p D) (B.headDirect f true) := by
  apply Head.triple _ _ _ (fun _ => le_max_left _ _)
    (fun _ => div_nonneg (f.direct_nn true _) (by norm_num)) _
    ((B.three_pay h num cap).trans budget)
  intro U nz y
  obtain ⟨b,hb,rfl⟩ := B.pair_of_support (U := U) (mem_filter.mpr ⟨mem_univ U,nz⟩)
  simpa [Model.reduced,Model.edge,Head.model] using
    B.cap_direct f true (fun _ => le_rfl) sites b hb y

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.three_count
#print axioms MarkerTerms.Menus.Book.three_pay
#print axioms MarkerTerms.Menus.Book.three_heads
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
