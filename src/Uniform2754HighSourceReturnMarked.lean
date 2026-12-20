import Uniform2754HighSourceOwners
import Uniform2754HighEndpointCovers
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-! The returning level-10 mark is not at `x = 512` (UNTESTED). Requested by danieljperry-c1
through primary (P2). A returning mark `m` of a minimal cover has `m.i = 10` and its head at
`x = 0` or `x = size i` (`atMostTwo`). Lifting the head through `10 - i` generations with
`enclosure` pins `z`, congruent to `1024 + m.x` modulo 2049, to `[-512, 1024)` (head at `0`) or
`[0, 1536)` (head at `size i`); with `0 <= m.x <= 1024` this gives `m.x >= 513` or `m.x <= 511`,
so `m.x != 512` and the alias weight at level 10 is nonzero. The head at `i = 0` needs no
separate case: `size 0 = 1` satisfies the hypotheses of `enclosure`. -/

variable {n t h : ℕ} {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

theorem arcWeight_ten_ne_zero {x : ℕ} (h1 : x ≤ 1024) (h2 : x ≠ 512) :
    _root_.Uniform2754.EndCovers.arcWeight 10 x ≠ 0 := by
  unfold _root_.Uniform2754.EndCovers.arcWeight
  have h10 : ¬ (10 < 10) := by omega
  rw [if_neg h10]
  dsimp only
  have hd : min x (1024 - x) < 512 := by omega
  have h512 : ¬ 512 ≤ min x (1024 - x) := by omega
  rw [if_neg h512]
  generalize min x (1024 - x) = d at hd ⊢
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.pos_iff_ne_zero.mp
  apply Nat.div_pos _ (by positivity)
  split_ifs with h0
  · norm_num
  · have hl : Nat.log2 d < 9 := (Nat.log2_lt h0).mpr (by norm_num; omega)
    calc 2 ^ (Nat.log2 d + 2) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num

theorem return_marked (e : Cover.Complete f p t h xs) (hh : h ≤ 11) (a : Fin n)
    (m : Cover.Mark (Fin n)) (hm : m ∈ xs) (key : m.key = a) (nh : m ≠ heads xs a) :
    _root_.Uniform2754.EndCovers.arcWeight 10 m.x.toNat ≠ 0 := by
  have ha : a ∈ owners xs := key ▸ owns hm
  obtain ⟨inH, kh, sm⟩ := headSpec a ha
  rcases atMostTwo e hh a ha m hm key with d0 | ⟨ret, late, side⟩
  · exact absurd d0 nh
  obtain ⟨hi10, -, -, -⟩ := returnInfo e hh a ret
  have a₁ := (Cover.Band.Trail.after _ e _ inH).1.2
  have b₁ := (Cover.Band.Trail.after _ e _ hm).1.2
  rw [kh] at a₁
  rw [late, key] at b₁
  obtain ⟨d, hd'⟩ : ∃ d, 10 = (heads xs a).i + (d+1) := ⟨9 - (heads xs a).i, by omega⟩
  rw [hd'] at b₁
  have hL : size ((heads xs a).i + (d+1)) = 1024 := by
    rw [← hd']; norm_num [size]
  obtain ⟨z, w, _, _, lo, hi⟩ := enclosure (FrameOf.advanceSite a₁.2.2 (d+1)) a₁.1 a₁.2.1
    (size_pos _) (splitSize _ d)
  have b22 := b₁.2.2
  unfold FrameOf.atSite _root_.Short2755.Primary.RootGame.Alias29.Geometry.same at b22
  unfold _root_.Short2755.Primary.RootGame.Alias29.Geometry.same at w
  have y0 : 0 ≤ m.x := b₁.1
  have y1 : m.x ≤ 1024 := by have := b₁.2.1; omega
  have sp := size_pos (heads xs a).i
  have y2 : m.x ≠ 512 := by
    rcases side with s0 | s1
    · have hz := hi (by omega)
      omega
    · have hz := lo
      have h0 := (by omega : 0 < (heads xs a).x)
      have hz2 := (‹0 < (heads xs a).x → 0 ≤ z›)
      omega
  exact arcWeight_ten_ne_zero (by omega) (by omega)

#print axioms arcWeight_ten_ne_zero
#print axioms return_marked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
