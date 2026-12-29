import Uniform2752InteriorBandLateTree

/-! Every subtree term has at most one marker on each exterior
boundary, even when several ages realize that coordinate. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
open Finset
set_option autoImplicit false

theorem single {n i : ℕ} {l r x : ℤ} (lt : i < n)
    (lo : l ≤ x * 2^(n-i)) (hi : x * 2^(n-i) ≤ r) : Box n i l r {(i,x)} := by
  constructor
  · simpa using lt
  · simpa [coord] using And.intro lo hi
  · simp [Thin]
  · simp [Thin]

theorem boxes (n i : ℕ) (x : ℤ) (h : ℕ) (e : n = i+h) (A : Term)
    (ha : A ∈ tree i x h) : Box n i (x*2^h) ((x+1)*2^h) A := by
  induction h generalizing i x A with
  | zero => simp [tree] at ha
  | succ h ih =>
    let l := 2*x*2^h
    let c := (2*x+1)*2^h
    let r := (2*x+1+1)*2^h
    have p : l < c := mul_lt_mul_of_pos_right (by omega : 2*x < 2*x+1) (by positivity)
    have q : c < r := mul_lt_mul_of_pos_right (by omega : 2*x+1 < 2*x+1+1) (by positivity)
    have L : x*2^(h+1) = l := by unfold l; ring
    have R : (x+1)*2^(h+1) = r := by unfold r; ring
    rw [L,R]
    rw [tree,join] at ha
    obtain ⟨⟨B,C⟩,mem,rfl⟩ := mem_image.mp ha
    obtain ⟨b,d⟩ := mem_product.mp mem
    refine Box.merge ?_ ?_ p q
    · rcases mem_insert.mp b with rfl|hb
      · apply single (by omega)
        · rw [show n-i=h+1 by omega,L]
        · rw [show n-i=h+1 by omega,L]; exact p.le
      exact (ih (i+1) (2*x) (by omega) B hb).widen
    · rcases mem_insert.mp d with rfl|hd
      · apply single (by omega)
        · rw [show n-i=h+1 by omega,R]; exact q.le
        · rw [show n-i=h+1 by omega,R]
      exact (ih (i+1) (2*x+1) (by omega) C hd).widen

theorem siblings (i h : ℕ) (x : ℤ) {A B : Term}
    (a : A ∈ tree (i+1) (2*x) h) (b : B ∈ tree (i+1) (2*x+1) h) :
    (A ∩ B).card ≤ 1 :=
  overlap (boxes _ _ _ _ rfl A a) (boxes _ _ _ _ rfl B b)

#print axioms siblings
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
