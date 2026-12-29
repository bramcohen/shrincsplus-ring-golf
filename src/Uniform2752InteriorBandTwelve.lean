import Uniform2752InteriorBandDirectSum

/-! The interior contribution at offset twelve excludes all older
endpoints. At thirteen a double interior hit excludes every endpoint. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {S : Finset Arc} {r : ℤ} {n : ℕ}

theorem end_fee (h : Minimal S) (sub : S ⊆ donors) (hn : n ∈ Icc 12 16) :
    ∑ x ∈ S, price n x ≤ ((2^(17-n)-1 : ℕ) : ℚ) * 244 / 1143 +
      ∑ x ∈ S with mid x, price n x := by
  have a := endpoints (n := n) h sub (by positivity : 0 ≤ ((((2^(17-n)-1)*13 : ℕ) : ℚ)/127))
    (by positivity : 0 ≤ ((((2^(17-n)-1)*7 : ℕ) : ℚ)/63))
    (fun x hx fx => price_le (by decide : 0 < 127) ((endpoint_cap n hn x (sub hx)).1 fx))
    (fun x hx nx => price_le (by decide : 0 < 63) ((endpoint_cap n hn x (sub hx)).2 nx))
  refine a.trans (le_of_eq ?_)
  rw [Nat.cast_mul,Nat.cast_mul]
  norm_num
  ring

theorem old_mid : ∀ x ∈ donors, mid x → x.1.val ≤ 2 := by decide +kernel

theorem raw_bound (x : Arc) (n : ℕ) : price n x ≤ raw n x :=
  div_le_self (by positivity) (surcharge_ge x)

theorem twelve (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 12 r x) :
    ∑ x ∈ S, price 12 x ≤ 7564/1143 := by
  by_cases e : (S.filter mid).Nonempty
  · obtain ⟨x,hx⟩ := e
    obtain ⟨sx,mx⟩ := mem_filter.mp hx
    have restrict (y : Arc) (hy : y ∈ S) (old : 2 ≤ y.1.val) : mid y := by
      by_contra bad
      have either : far y ∨ near y := by unfold mid at bad; tauto
      exact conflict (hit x sx) (hit y hy) (twelve_sep x (sub sx) y (sub hy) mx old either)
    let A := S.filter fun y => 2 ≤ y.1.val
    have bound (y : Arc) (hy : y ∈ A) : y.1.val = 2 ∧ mid y := by
      obtain ⟨sy,o⟩ := mem_filter.mp hy
      have m := restrict y sy o
      exact ⟨le_antisymm (old_mid y (sub sy) m) o,m⟩
    have one : A.card ≤ 1 := by
      refine card_le_one.mpr fun y hy z hz => ?_
      have a := (mem_filter.mp hy).1
      have b := (mem_filter.mp hz).1
      by_contra ne
      exact conflict (hit y a) (hit z b) (twelve_mid y (sub a) z (sub b)
        (bound y hy).2 (bound z hz).2 (bound y hy).1 (bound z hz).1 ne)
    have young : (S.filter fun y => ¬ 2 ≤ y.1.val).card ≤ 3 := by
      have inc : (S.filter fun y => ¬ 2 ≤ y.1.val) ⊆ {(1,0),(1,1),(1,2)} := by
        intro y hy
        obtain ⟨sy,no⟩ := mem_filter.mp hy
        have lag := (hit y sy).1
        have good := (donors_iff y).mp (sub sy)
        have val := (mem_filter.mp good.1).2
        have eq : y.1.val = 1 := by omega
        rw [eq] at val
        simp only [mem_insert,mem_singleton,Prod.ext_iff,Fin.ext_iff]
        norm_num at val ⊢
        omega
      exact (card_le_card inc).trans (by decide)
    rw [← sum_filter_add_sum_filter_not S (fun y => 2 ≤ y.1.val)]
    have u : ∑ y ∈ A, price 12 y ≤ 3 := single (by norm_num) one fun y hy =>
      (raw_bound y 12).trans (by norm_num [raw,(bound y hy).1])
    have v : ∑ y ∈ S with ¬2 ≤ y.1.val, price 12 y ≤ 3 := by
      have step (y : Arc) (hy : y ∈ S.filter fun y => ¬2 ≤ y.1.val) : price 12 y ≤ 1 := by
        obtain ⟨sy,no⟩ := mem_filter.mp hy
        have lag := (hit y sy).1
        exact (raw_bound y 12).trans (by norm_num [raw,show y.1.val = 1 by omega])
      refine (sum_le_sum step).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast young
    exact (add_le_add u v).trans (by norm_num)
  have a := end_fee (n := 12) h sub (by decide)
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at a
  exact a.trans (by norm_num)

#print axioms twelve
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
