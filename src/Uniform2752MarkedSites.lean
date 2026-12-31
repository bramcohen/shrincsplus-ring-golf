import Alias29ContactsDraw

/-! Count paths visiting two prescribed sites by encoding the initial owner
and prefix together, then keeping the intervening bits and free suffix. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths
open scoped Classical
noncomputable section

private theorem dir_eq {p q : Path} {a n i : ℕ}
    (h : read p a n = read q a n) (lo : a ≤ i) (hi : i < a+n) :
    p.dir i = q.dir i := by
  have e := congrFun h ⟨i-a,by omega⟩
  change p.dir (a+(i-a)) = q.dir (a+(i-a)) at e
  rwa [Nat.add_sub_of_le lo] at e

theorem site_count {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u}
    (auth : Authentic p key) (S : Finset X) (s n : ℕ) (h : s+n ≤ 44)
    (a b : Site) (left : ∀ x ∈ S, (p x).site s = a)
    (right : ∀ x ∈ S, (p x).site (s+n) = b) :
    S.card ≤ ceiling (u*2^s) * (ceiling (2^n) * 2^(44-(s+n))) := by
  let code := fun x => (key x).val * 2^s + encode s (read (p x) 0 s)
  let A := band 0 (u*2^s) a.val
  let B := fiber a.val n b.val
  have count : S.card ≤ (A ×ˢ (B ×ˢ (univ : Finset (Bits (44-(s+n)))))).card := by
    refine card_le_card_of_injOn
      (fun x => (code x,read (p x) s n,read (p x) (s+n) (44-(s+n)))) ?_ ?_
    · intro x hx
      refine mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,mem_univ _⟩⟩
      · have e := position (p x) 0 s
        rw [zero_add,left x hx,auth.1 x] at e
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by
          rw [zero_add]
          exact flatten_lt (key x).isLt _⟩,e.symm⟩
      · have e := position (p x) s n
        rw [right x hx,left x hx] at e
        exact mem_filter.mpr ⟨mem_univ _,e.symm⟩
    · intro x _ y _ eq
      obtain ⟨e,f⟩ := Prod.mk.inj eq
      obtain ⟨m,t⟩ := Prod.mk.inj f
      unfold code at e
      have l : (key x).val = (key y).val := by
        rcases lt_trichotomy (key x).val (key y).val with lt|same|gt
        · have := flatten_lt lt (read (p x) 0 s)
          omega
        · exact same
        · have := flatten_lt gt (read (p y) 0 s)
          omega
      rw [l] at e
      have r := faithful s (Nat.add_left_cancel e)
      apply auth.2 x y (Fin.ext l)
      intro i hi
      by_cases hs : i < s
      · exact dir_eq r (by omega) (by omega)
      by_cases hn : i < s+n
      · exact dir_eq m (by omega) hn
      exact dir_eq t (by omega) (by omega)
  rw [card_product,card_product,card_univ,bitCount] at count
  exact count.trans (Nat.mul_le_mul (bandMax ..) (Nat.mul_le_mul_right _ (fiberCap ..)))

#print axioms site_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
