import Uniform2754IncompleteGuardEndpoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace GuardTile
open _root_.Uniform2754.IncompleteRows (Roots lowerNode upperNode)

/-- The degree grid can be finer than the eighth-root grid used for endpoints. -/
def grids (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) : Roots where
  up n := (_root_.Uniform2754.IncompleteRows.RootGrid.roots (s n) (hs n)).up n
  sound n x hn := (_root_.Uniform2754.IncompleteRows.RootGrid.roots (s n) (hs n)).sound n x hn

theorem gridsMono (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (n : ℕ) :
    Monotone ((grids s hs).up n) := _root_.Uniform2754.IncompleteRows.RootGrid.mono (s n) (hs n) n

def mixed : Roots := grids (fun n => if n = 8 then 2^64 else 2^128)
  (fun _ => by split <;> positivity)

def amount (R : Roots) (a r : ℕ) : ℚ :=
  max (2^a * lagPrice R r a 0) (2^(a-1) * lagPrice R r a 1)

theorem amountNN (R : Roots) (a r : ℕ) : 0 ≤ amount R a r := by
  unfold amount lagPrice
  exact le_trans (by positivity) (le_max_left _ _)

/-- A small data obligation. The numerical test covers all 7 offsets and
3 nonzero marking degrees. A common 64-bit grid fails this comparison. -/
def Checked (R : Roots) : Prop :=
  ∀ a ≤ 6, ∀ r, 2 ≤ r → r ≤ 4 →
    let p := fun e => ((_root_.Uniform2754.IncompleteRows.price R a e 0).2 : ℚ)
    let l := lowerNode r
    let b := upperNode r
    let w := 8*(r-1)-r*l
    let m := r*(b-l)
    amount R a r ^ m ≤ p l ^ (m-w) * p b ^ w

def charge (R : Roots) (a h r : ℕ) : ℚ :=
  (2^a)^(h-r) * amount R a r ^ r / 2^(11*h)

theorem scales (R : Roots) (checked : Checked R) {a r : ℕ} (ha : a ≤ 6)
    (lo : 2 ≤ r) (hi : r ≤ 4) (h : ℕ) :
    let p := fun e => scale (_root_.Uniform2754.IncompleteRows.price R a e 0) h r
    let l := lowerNode r
    let b := upperNode r
    let w := 8*(r-1)-r*l
    let m := r*(b-l)
    charge R a h r ^ m ≤ p l ^ (m-w) * p b ^ w := by
  let l := lowerNode r
  let b := upperNode r
  let w := 8*(r-1)-r*l
  let m := r*(b-l)
  have le : w ≤ m := by
    unfold w m l b lowerNode upperNode
    interval_cases r <;> decide
  let y := fun e => ((_root_.Uniform2754.IncompleteRows.price R a e 0).2 : ℚ)
  let c := ((2:ℚ)^a)^(h-r) / 2^(11*h)
  have eq (e : ℕ) : scale (_root_.Uniform2754.IncompleteRows.price R a e 0) h r = c * y e ^ r := by
    unfold scale c y
    simp only [_root_.Uniform2754.IncompleteRows.price,tsub_zero,NNRat.cast_pow,NNRat.cast_ofNat]
    ring
  have z : charge R a h r = c * amount R a r ^ r := by unfold charge c; ring
  have q : amount R a r ^ m ≤ y l ^ (m-w) * y b ^ w := checked a ha r lo hi
  have up := pow_le_pow_left₀ (pow_nonneg (amountNN R a r) m) q r
  have cn : 0 ≤ c^m := by unfold c; positivity
  have v := mul_le_mul_of_nonneg_left up cn
  dsimp only
  rw [z,eq,eq]
  change (c * amount R a r ^ r)^m ≤ (c * y l ^ r)^(m-w) * (c * y b ^ r)^w
  simp only [mul_pow,←pow_mul] at v ⊢
  rw [mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel le]
  simpa only [Nat.mul_comm] using v

#print axioms scales
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
