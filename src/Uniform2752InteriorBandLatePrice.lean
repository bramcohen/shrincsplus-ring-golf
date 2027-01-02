import Uniform2752InteriorBandLateTree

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

def bill (p : ℚ) (F : Family) := ∑ A ∈ F, p^A.card

theorem join_le (p : ℚ) (pos : 0 ≤ p) (F G : Family) :
    bill p (join F G) ≤ ∑ A ∈ F, ∑ B ∈ G, p^(A ∪ B).card := by
  rw [bill,join,← sum_product']
  exact sum_image_le_of_nonneg fun _ _ => by positivity

theorem together (p : ℚ) (pos : 0 < p) (small : p ≤ 1) (A B : Term)
    (cap : (A ∩ B).card ≤ 1) :
    p^(A ∪ B).card ≤ p^A.card * p^B.card / p := by
  apply (le_div_iff₀ pos).mpr
  rw [← pow_succ,← pow_add]
  apply pow_le_pow_of_le_one pos.le small
  have := card_union_add_card_inter A B
  omega

theorem apart (p : ℚ) (a : Mark) (A : Term) (ha : a ∉ A) :
    p^(({a} : Term) ∪ A).card = p * p^A.card := by
  rw [singleton_union,card_insert_of_notMem ha,pow_succ,mul_comm]

theorem total (p : ℚ) (pos : 0 < p) (small : p ≤ 1) (F G : Family)
    (a b : Mark) (ne : a ≠ b) (newA : ∀ A ∈ F, a ∉ A ∧ b ∉ A)
    (newB : ∀ B ∈ G, a ∉ B ∧ b ∉ B)
    (cap : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).card ≤ 1) :
    bill p (join (insert {a} F) (insert {b} G)) ≤
      p^2 + p*bill p G + (p*bill p F + bill p F * bill p G / p) := by
  have na : ({a} : Term) ∉ F := fun h => (newA _ h).1 (mem_singleton_self _)
  have nb : ({b} : Term) ∉ G := fun h => (newB _ h).2 (mem_singleton_self _)
  refine (join_le p pos.le _ _).trans ?_
  rw [sum_insert na,sum_insert nb,apart p a _ (by simpa using ne),card_singleton,pow_one,sq]
  apply add_le_add
  · rw [bill,mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun B hb => (apart p a B (newB B hb).1).le)
  rw [bill,bill,mul_sum,sum_mul,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  rw [sum_insert nb,union_comm A {b},apart p b A (newA A ha).2,mul_sum,sum_div]
  exact add_le_add le_rfl (sum_le_sum fun B hb => together p pos small A B (cap A ha B hb))

def value (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | h+1 => let v := value p h; p^2 + 2*p*v + v^2/p

theorem fresh (i h : ℕ) (x y : ℤ) {A : Term} (mem : A ∈ tree (i+1) x h) :
    (i,y) ∉ A := by
  intro ha
  exact Nat.not_succ_le_self i ((boxes _ _ _ _ rfl A mem).age _ ha).1

theorem priced (p : ℚ) (pos : 0 < p) (small : p ≤ 1) (i : ℕ) (x : ℤ) (h : ℕ) :
    bill p (tree i x h) ≤ value p h := by
  induction h generalizing i x with
  | zero => simp [bill,tree,value]
  | succ h ih =>
    let F := tree (i+1) (2*x) h
    let G := tree (i+1) (2*x+1) h
    have left : bill p F ≤ value p h := ih _ _
    have right : bill p G ≤ value p h := ih _ _
    have zero : ∀ H, 0 ≤ bill p H := fun H => sum_nonneg fun _ _ => by positivity
    rw [tree,value]
    refine (total p pos small F G (i,x) (i,x+1) (by simp)
      (fun _ ha => ⟨fresh _ _ _ _ ha,fresh _ _ _ _ ha⟩)
      (fun _ hb => ⟨fresh _ _ _ _ hb,fresh _ _ _ _ hb⟩)
      (fun _ ha _ hb => siblings i h x ha hb)).trans ?_
    refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left right pos.le))
      (add_le_add (mul_le_mul_of_nonneg_left left pos.le)
        (div_le_div_of_nonneg_right (mul_le_mul left right (zero G) ((zero F).trans left)) pos.le))) ?_
    exact le_of_eq (by ring)

end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
