import Uniform2752LargeFirstBands
import Alias29ContactsInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem central_pick {xs : List Arc} (h : xs ∈ triples) (ys : List Marker) :
    ∃ i : Pick xs ys, age xs ys i = 1 ∧ coordX xs ys i = 1 := by
  simp only [triples,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨.inl ⟨1,by decide⟩,rfl,rfl⟩

theorem no_central (s x : ℕ) (b : Bool) (hs : s < 512) (hx : x < 1024) :
    (if b then 2*(s:ℤ)-x+1 else (x:ℤ)-2*s) % 2049 ≠ 1025 % 2049 := by
  have sep : ∀ z : ℤ, -1024 < z → z < 1025 → z % 2049 ≠ 1025 % 2049 := by intro z lo hi; omega
  apply sep <;> split <;> omega

theorem owner_limit (k : Fin 3) (j : ℕ) (early : j + 2 < 7-k.val) :
    16*2^k.val*2^j ≤ 256 := by
  rw [mul_assoc,← pow_add]
  have h : k.val+j ≤ 4 := by omega
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) h)

variable {q : ℕ}

theorem no_early_marker (k : Fin 3) (j : ℕ) (early : j + 2 < 7-k.val)
    (a : Bucket q) (r : Ticket) (l : Fin q) :
    ¬ (firstFrame k r j).marker (Event.tapes k a) (j+1) 1 1 l := by
  have small := owner_limit k j early
  change Event.width k * 2^j ≤ 256 at small
  have hw := (pathWidth (Event.path k r) (Event.owner k r).isLt j).trans_le small
  have hs : (firstFrame k r j).site.val < 512 := by
    change (2*((Event.path k r).site j).val + (!(Event.path k r).dir j).toNat)%2049 < 512
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    cases (Event.path k r).dir j <;> simp <;> omega
  have hx : ((Event.tapes k a).pos l (j+1+1)).val < 1024 := by
    have h := pathWidth (Event.path k (a l)) (Event.owner k (a l)).isLt (j+1+1)
    refine h.trans_le ?_
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    omega
  intro hit
  exact no_central _ _ (firstFrame k r j).reverse hs hx hit.2.2

theorem triple_zero (k : Fin 3) (j : ℕ) (early : j + 2 < 7-k.val)
    (a : Bucket q) (r : Ticket) {xs : List Arc} (h : xs ∈ triples) (n c : ℕ) :
    routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs n c = 0 := by
  unfold routePrice
  apply choices_zero
  intro ys _
  obtain ⟨i,ha,hx⟩ := central_pick h ys
  unfold markerPrice assignments
  split
  · apply sum_eq_zero
    intro e _
    apply if_neg
    intro all
    have hit := all i
    simp only [ha,hx] at hit
    exact no_early_marker k j early a r (e i) hit
  · rfl

#print axioms triple_zero
#print axioms central_pick
#print axioms no_central
#print axioms owner_limit
#print axioms no_early_marker

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
