import Uniform2754HighSourceResidue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) (g : List Cover.Tile)
    (f : Fin g.length ↪ Fin n)
theorem survivalCap (hi : i<44) (j : ℕ) (prior : j < i)
    (small : Event.width k * 2^(j+1) ≤ 1024) (age : i+2-j ≤ 9)
    (tr : g ∈ Cover.triples) :
    priceBoxes (frontRule k x i g hi f).yes ≤
      probability (history (demanded k x i g f)) *
        ((n-g.length:ℕ) * (1/((Event.width k:ℚ)*2^j))) := by
  have bound : ∀ r ∈ Cover.triples, ∀ z ∈ r, z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 := by decide
  let A := fun (a : Fin n) (b : Bucket n) =>
    history (demanded k x i g f) b ∧ follows k x (b a) j
  rw [←(frontRule k x i g hi f).pass.total]
  refine le_trans (bucketUnion _ (unused g f) A _ ?_ (spareFollow k x i g f j (by omega))) ?_
  · rintro b ⟨first,marks⟩
    obtain ⟨a,w,_⟩ := earlierSurvivor k x b first prior small
    have occ (l) : occupied k x i (g.get l) (b (f l)) := marks l (by simp)
    refine ⟨a,mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_,w⟩
    · intro e
      obtain ⟨l,_,rfl⟩ := mem_image.mp e
      obtain ⟨d,u,v⟩ := bound g tr _ (List.get_mem g l)
      exact earlyFar k x _ prior.le (by omega) d u v (occ l) (w j le_rfl)
    intro c l e
    exact e ▸ occ l
  · rw [sum_const,nsmul_eq_mul,unusedCard]
    exact le_of_eq (mul_left_comm _ _ _)
#print axioms survivalCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
