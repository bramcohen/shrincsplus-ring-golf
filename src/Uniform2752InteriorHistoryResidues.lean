import Uniform2752InteriorHistoryFresh
import Uniform2752InteriorBandLabelStep

/-! Identify the prefix-count formula with the actual fresh owner
pairs. Quotients label residue hits and remainders label suffixes. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Uniform2752InteriorBandRates
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem residue_count (a n z : ℕ) (hz : z < 2049) :
    (fiber a n z).card = nh (a+n) z - nh a z := by
  rw [← Nat.card_Ico]
  unfold nh
  apply card_bij (fun i _ => i/2049)
  · intro i hi
    obtain ⟨r,e⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp r
    exact mem_Ico.mpr (by omega)
  · intro i hi j hj eq
    have x := (mem_filter.mp hi).2
    have y := (mem_filter.mp hj).2
    omega
  · intro t ht
    obtain ⟨lo,up⟩ := mem_Ico.mp ht
    exact ⟨2049*t+z,mem_filter.mpr ⟨mem_Ico.mpr (by omega),by omega⟩,by omega⟩

theorem owner_exact {u w z : ℕ} (hw : w < u) (hz : z < 2049) (s : ℕ) :
    (ownerPairs u w (2^s) z).card = freshHits u w s z := by
  let n := 2^s
  have pos : 0 < n := by unfold n; positivity
  have endpt := Nat.mul_le_mul_right n hw
  rw [Nat.succ_mul] at endpt
  have sub : fiber (w*n) n z ⊆ fiber 0 (u*n) z := by
    intro x hx
    obtain ⟨r,e⟩ := mem_filter.mp hx
    have := (mem_Ico.mp r).2
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),e⟩
  let F := fiber 0 (u*n) z \ fiber (w*n) n z
  have eq : F.card = freshHits u w s z := by
    unfold F freshHits
    rw [card_sdiff_of_subset sub,residue_count _ _ _ hz,residue_count _ _ _ hz,
      Nat.zero_add,Nat.add_mul,one_mul]
    have zero : nh 0 z = 0 := by unfold nh; omega
    rw [zero,Nat.sub_zero]
  rw [← eq]
  apply card_bij (fun p _ => p.1*n+p.2)
  · rintro ⟨i,j⟩ h
    obtain ⟨pair,e⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp pair
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have lt : j < n := mem_range.mp hj
    have top : i*n+j < u*n := block_lt (mem_range.mp hi) lt
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),e⟩,?_⟩
    intro bad
    obtain ⟨lo,up⟩ := mem_Ico.mp (mem_filter.mp bad).1
    rcases lt_or_gt_of_ne ne with h|h
    · exact (block_lt h lt).not_ge lo
    have bound := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at bound
    exact up.not_ge (bound.trans (Nat.le_add_right _ _))
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' e
    have a : j < n := mem_range.mp (mem_product.mp (mem_filter.mp h).1).2
    have b : l < n := mem_range.mp (mem_product.mp (mem_filter.mp h').1).2
    dsimp at e
    rcases lt_trichotomy i k with lt|rfl|gt
    · have := block_lt lt a
      omega
    · exact Prod.ext rfl (Nat.add_left_cancel e)
    · have := block_lt gt b
      omega
  · intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    obtain ⟨r,e⟩ := mem_filter.mp mem
    have top : x < u*n := by simpa using (mem_Ico.mp r).2
    have rem := Nat.mod_lt x pos
    have ident : x/n*n+x%n = x := by rw [mul_comm (x/n),Nat.div_add_mod]
    have ne : x/n ≠ w := by
      intro same
      rw [same] at ident
      exact out (mem_filter.mpr ⟨mem_Ico.mpr (by omega),e⟩)
    exact ⟨(x/n,x%n),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_erase.mpr ⟨ne,mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr top)⟩,
        mem_range.mpr rem⟩,by change (x/n*n+x%n)%2049 = z; rwa [ident]⟩,ident⟩

theorem rate_exact {u w z : ℕ} (hw : w < u) (hz : z < 2049) (s : ℕ) :
    rate u w s z = 2048 * (freshHits u w s z : ℚ) / (((u-1 : ℕ) : ℚ)*2^s) := by
  rw [rate,owner_exact hw hz s]
  simp

#print axioms residue_count
#print axioms owner_exact
#print axioms rate_exact
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
