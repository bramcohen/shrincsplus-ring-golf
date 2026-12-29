import Uniform2752InteriorBandLateHit

/-! Every fully blocked subtree has a term all of whose markers
are present. At height one both endpoints are forced. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
open Finset
set_option autoImplicit false

theorem empty_leaf {P : Mark → Prop} {i : ℕ} {x : ℤ} (full : Full P i i x 0) : False := by
  obtain ⟨k,hk,lt,_⟩ := full x (by simp) (by simp)
  omega

theorem witness {P : Mark → Prop} {n i h : ℕ} {x : ℤ} (e : n = i+h)
    (full : Full P n i x h) : ∃ A ∈ tree i x h, ∀ a ∈ A, P a := by
  induction h generalizing i x with
  | zero =>
    rw [Nat.add_zero] at e
    subst n
    exact (empty_leaf full).elim
  | succ h ih =>
    have branch (b : ℕ) (bit : b ≤ 1) :
        ∃ A ∈ insert {(i,x+b)} (tree (i+1) (2*x+b) h), ∀ a ∈ A, P a := by
      rcases half e full b bit with now|next
      · exact ⟨_,mem_insert_self _ _,by simpa using now⟩
      obtain ⟨A,mem,all⟩ := ih (by omega : n = i+1+h) next
      exact ⟨A,mem_insert_of_mem mem,all⟩
    obtain ⟨A,ha,pa⟩ := branch 0 (by decide)
    obtain ⟨B,hb,pb⟩ := branch 1 (by decide)
    simp only [Nat.cast_zero,add_zero] at ha
    simp only [Nat.cast_one] at hb
    rw [tree,join]
    exact ⟨A ∪ B,mem_image.mpr ⟨(A,B),mem_product.mpr ⟨ha,hb⟩,rfl⟩,
      fun a ha => (mem_union.mp ha).elim (pa a) (pb a)⟩

theorem endpoint {P : Mark → Prop} (full : Full P 1 0 0 1) (b : ℕ) (bit : b ≤ 1) :
    P (0,b) := by
  simpa using (half rfl full b bit).resolve_right empty_leaf

#print axioms witness
#print axioms endpoint
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
