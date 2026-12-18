import Rect
namespace Short2755.Primary.RootGame
open Finset Alt131.Bucket
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000

def residue (y k : ℕ) : Fin 5 := ⟨(k+y/524288)%5,Nat.mod_lt _ (by decide)⟩
def uniform (y : ℕ) (f : ℕ → Fin 5 → ℚ) :=
  (∑ k ∈ range Alt131.Bucket.N, f (k/5) (residue y k)) / Alt131.Bucket.N

theorem generic (n r y : ℕ) (f : ℕ → Fin 5 → ℚ)
    (fw : ∀ k < n, k/5 ≤ r ∧ k/5*5+rem5 (residue y k).val y = k ∧
      k/5 < Alt131.Bucket.count (rem5 (residue y k).val y))
    (bw : ∀ u (s : Fin 5), u < Alt131.Bucket.count (rem5 s.val y) →
      u*5+rem5 s.val y < n ∧ (u*5+rem5 s.val y)/5 = u ∧ residue y (u*5+rem5 s.val y) = s) :
    (∑ k ∈ range n, f (k/5) (residue y k)) =
      ∑ u ∈ range (r+1), ∑ s : Fin 5,
        if u < Alt131.Bucket.count (rem5 s.val y) then f u s else 0 := by
  let domain := (range (r+1) ×ˢ (univ : Finset (Fin 5))).filter (fun p => p.1 < Alt131.Bucket.count (rem5 p.2.val y))
  have eq : (∑ k ∈ range n, f (k/5) (residue y k)) = ∑ p ∈ domain, f p.1 p.2 := by
    apply sum_bij (fun k _ => (k/5,residue y k))
    · intro k hk
      have h := fw k (mem_range.mp hk)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.1),mem_univ _⟩,h.2.2⟩
    · intro k hk l hl e
      have a : k/5*5+rem5 (residue y k).val y = k := (fw k (mem_range.mp hk)).2.1
      have b : l/5*5+rem5 (residue y l).val y = l := (fw l (mem_range.mp hl)).2.1
      obtain ⟨p,r⟩ := Prod.mk.inj e
      rw [p,r,b] at a
      exact a.symm
    · rintro ⟨u,s⟩ hs
      unfold domain at hs
      have h := bw u s (mem_filter.mp hs).2
      exact ⟨u*5+rem5 s.val y,mem_range.mpr h.1,Prod.ext h.2.1 h.2.2⟩
    · intros; rfl
  rw [eq]
  unfold domain
  rw [sum_filter,sum_product]

theorem quotient (y : ℕ) (f : ℕ → Fin 5 → ℚ) : uniform y f = cells y f := by
  unfold uniform cells
  apply congrArg (fun x : ℚ => x / (Alt131.Bucket.N : ℚ))
  apply generic
  · exact fun k h => cell y k h
  · intro u s h
    have e := recoverCell y u s h
    exact ⟨e.1,e.2.1,Fin.ext e.2.2⟩
#print axioms quotient
end Short2755.Primary.RootGame
