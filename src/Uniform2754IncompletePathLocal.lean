import Uniform2754HighSourceOrbitFirstWindow
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace Discount
variable {q : ℕ} (p : Tapes (Fin q))

theorem localCount (t h : ℕ) (z : Site) (small : h ≤ 11) :
    counts (mark (known p t)) h z ≤
    (localKnown p ⟨z,false⟩ t h 0 (size h)).card := by
  let S := localKnown p ⟨z,false⟩ t h 0 (size h)
  have eq := countHits {z} (known p t) h
  rw [sum_singleton] at eq
  rw [eq]
  have le := demandBound {z} h S small
  rw [card_singleton,min_eq_left (show 1 ≤ 2^h from Nat.succ_le_of_lt (by positivity : 0 < 2^h)),mul_one] at le
  refine le_trans (card_le_card ?_) le
  rintro ⟨y,i⟩ hit
  obtain ⟨d,m⟩ := mem_filter.mp hit
  obtain ⟨r,e⟩ := mem_product.mp d
  obtain rfl : y = z := mem_singleton.mp r
  have hi : i < 2^h := mem_range.mp e
  refine mem_filter.mpr ⟨d,mem_filter.mpr ⟨m,(i:ℤ),Int.natCast_nonneg i,?_,?_⟩⟩
  · rw [zero_add]
    unfold size
    exact_mod_cast hi
  simp only [FrameOf.atSite,seek,Geometry.same,Geometry.orient,Bool.false_eq_true,if_false,
    size,Int.natCast_emod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_comm (2^h : ℤ)]
  omega

#print axioms localCount
end Discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
