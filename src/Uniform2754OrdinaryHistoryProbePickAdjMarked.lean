import Uniform2754OrdinaryHistoryProbePickAdjTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

def marked (n d : ℕ) := if d=0 then 0 else (n-1).choose (d-1)

theorem markAt (S : Finset N) {i : N} (hi : i ∈ S) (d : ℕ) :
    ((powersetCard d S).filter (i ∈ ·)).card ≤ marked S.card d := by
  by_cases h : d=0
  · subst d
    simp [marked]
  rw [marked,if_neg h]
  let F := (powersetCard d S).filter (i ∈ ·)
  have sub : F.image (fun x => x.erase i) ⊆ powersetCard (d-1) (S.erase i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨inS,k⟩ := mem_filter.mp hy
    obtain ⟨l,s⟩ := mem_powersetCard.mp inS
    exact mem_powersetCard.mpr ⟨erase_subset_erase i l,by rw [card_erase_of_mem k,s]⟩
  have inj : Set.InjOn (fun x => Finset.erase x i) (F : Set (Finset N)) := by
    intro x hx y hy e
    dsimp only at e
    rw [←insert_erase (mem_filter.mp hx).2,←insert_erase (mem_filter.mp hy).2,e]
  have lim := card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard,card_erase_of_mem hi] at lim
  exact lim

theorem allHits (sub : T ⊆ S) (d : ℕ) :
    (∑ x ∈ powersetCard d S,(x∩T).card) ≤ T.card * marked S.card d := by
  have e (x : Finset N) : (x∩T).card = ∑ i ∈ T,if i∈x then 1 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    ext i
    simp [and_comm]
  simp_rw [e]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => marked S.card d) ?_) ?_
  · intro i hi
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact markAt S (sub hi) d
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

#print axioms allHits
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
