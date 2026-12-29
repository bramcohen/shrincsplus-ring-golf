import Uniform2752InteriorBandTwelve

/-! Assemble the seven direct caps. The bound is zero once the
last age-five donor has passed the ten-turn window. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {S : Finset Arc} {r : ℤ} {n : ℕ}

theorem thirteen (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 13 r x) :
    ∑ x ∈ S, price 13 x ≤ 1601/381 := by
  have age (x : Arc) (hx : x ∈ S) : 2 ≤ x.1.val := by have := (hit x hx).1; omega
  have cap (x : Arc) (hx : x ∈ S) (mx : mid x) : price 13 x ≤ 1 := by
    have e := le_antisymm (old_mid x (sub hx) mx) (age x hx)
    exact (raw_bound x 13).trans (by norm_num [raw,e])
  by_cases pair : (2,1) ∈ S ∧ (2,3) ∈ S
  · have inc : S ⊆ {(2,1),(2,3)} := by
      intro x hx
      simp only [mem_insert,mem_singleton]
      by_contra! bad
      exact (thirteen_rest x (sub hx) (age x hx) bad.1 bad.2).elim
        (conflict (hit _ pair.1) (hit x hx)) (conflict (hit _ pair.2) (hit x hx))
    have small : S.card ≤ 2 := (card_le_card inc).trans (by decide)
    have all (x : Arc) (hx : x ∈ S) : price 13 x ≤ 1 := by
      apply cap x hx
      rcases mem_insert.mp (inc hx) with rfl|e
      · decide
      rw [mem_singleton.mp e]
      decide
    refine (sum_le_sum all).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (by exact_mod_cast small : (S.card:ℚ) ≤ 2) (by norm_num)
  have one : (S.filter mid).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨sx,mx⟩ := mem_filter.mp hx
    obtain ⟨sy,my⟩ := mem_filter.mp hy
    by_contra ne
    rcases thirteen_pair x (sub sx) y (sub sy) mx my (age x sx) (age y sy) ne with
      e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact conflict (hit x sx) (hit y sy) e
    · exact pair ⟨sx,sy⟩
    exact pair ⟨sy,sx⟩
  have fee := single (f := price 13) (by norm_num : (0:ℚ) ≤ 1) one
    (fun x hx => cap x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  refine (end_fee (n := 13) h sub (by decide)).trans ((add_le_add le_rfl fee).trans ?_)
  norm_num

def direct : ℕ → ℚ
  | 10 => 13
  | 11 => 10
  | 12 => 7564/1143
  | 13 => 1601/381
  | 14 => 1708/1143
  | 15 => 244/381
  | 16 => 244/1143
  | _ => 0

theorem direct_sum (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit n r x)
    (hn : 10 ≤ n) (dest : n = 10 → 1536 ≤ r ∧ r ≤ 2048) :
    ∑ x ∈ S, price n x ≤ direct n := by
  by_cases late : 14 ≤ n
  · by_cases stop : n ≤ 16
    · have none : S.filter mid = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨sx,mx⟩ := mem_filter.mp hx
        have := old_mid x (sub sx) mx
        have := (hit x sx).1
        omega
      have a := end_fee (n := n) h sub (mem_Icc.mpr ⟨by omega,stop⟩)
      rw [none,sum_empty] at a
      refine a.trans ?_
      interval_cases n <;> norm_num [direct]
    have empty : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have := (hit x hx).1
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 17 ≤ n by omega)
    rw [empty,sum_empty,add_comm]
    exact le_rfl
  have hi : n ≤ 13 := by omega
  interval_cases n
  · exact ten_sum h sub hit (dest rfl)
  · exact eleven_sum h sub hit
  · exact twelve h sub hit
  exact thirteen h sub hit

#print axioms direct_sum
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
