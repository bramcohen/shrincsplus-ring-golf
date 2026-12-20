import Alias29ExternalEvent
/-!
The start blocks below the wrap (rabatelr-1, CH47, the pending early class of `hone`).  No `sorry`.  Additive.

`Blk a d s` : the site `s` lies in `[a 2^d, (a+1) 2^d)`, the sites at depth `d` below the start `a` while nothing
wraps mod 2049.

* `blk_step` : a child of a site of `Blk a d` is in `Blk a (d+1)` when `(a+1) 2^(d+1) <= 2049`.
* `blk_unique` : a site is in the block of at most one start.
* `blk_path` : a path whose start is `< w` is in the block of its start at every depth `d` with `w 2^d <= 2049`.
* `off_blk_site`, `off_blk_step` : (`width k * 2^d <= 2049`, resp. `2^(d+1)`) a helper whose start differs from the
  target's is not at a site of the target's block at date `d`, and neither child of its site at `d` is in the
  target's block at depth `d + 1`.  These are the geometry of `hone` with rate 0 for a pending helper.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts
open _root_.Alias29.Digest (Ticket)

/-- The block of the start `a` at depth `d`. -/
def Blk (a d : ℕ) (s : Site) : Prop := a * 2 ^ d ≤ s.val ∧ s.val < (a + 1) * 2 ^ d

theorem blk_step {a d : ℕ} {v : Site} (h : Blk a d v) (hw : (a + 1) * 2 ^ (d + 1) ≤ 2049)
    (b : Bool) : Blk a (d + 1) (step v b) := by
  obtain ⟨h1, h2⟩ := h
  have hb := Bool.toNat_le b
  unfold Blk
  rw [pow_succ] at hw ⊢
  have e : (step v b).val = 2 * v.val + b.toNat := by
    show (2 * v.val + b.toNat) % 2049 = _
    apply Nat.mod_eq_of_lt
    nlinarith
  rw [e]
  constructor <;> nlinarith

theorem blk_unique {a a' d : ℕ} {s : Site} (h : Blk a d s) (h' : Blk a' d s) : a = a' := by
  have e1 := Nat.div_eq_of_lt_le h.1 h.2
  have e2 := Nat.div_eq_of_lt_le h'.1 h'.2
  rw [← e1, ← e2]

theorem blk_path (p : Path) (w : ℕ) (hp : (p.site 0).val < w) :
    ∀ d, w * 2 ^ d ≤ 2049 → Blk (p.site 0).val d (p.site d) := by
  intro d
  induction d with
  | zero => intro _; constructor <;> simp
  | succ d ih =>
    intro hw
    have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
    have ih' := ih (le_trans (Nat.mul_le_mul_left w hpow) hw)
    rw [p.follows d]
    exact blk_step ih' (le_trans (Nat.mul_le_mul_right _ hp) hw) (p.dir d)

theorem owner_lt (k : Fin 3) (y : Ticket) : ((Event.path k y).site 0).val < Event.width k :=
  (Event.owner k y).isLt

theorem off_blk_site (k : Fin 3) (x y : Ticket) (d : ℕ) (hw : Event.width k * 2 ^ d ≤ 2049)
    (hoff : (Event.path k y).site 0 ≠ (Event.path k x).site 0) (s : Site)
    (hs : Blk ((Event.path k x).site 0).val d s) : (Event.path k y).site d ≠ s := by
  intro h
  have hy := blk_path (Event.path k y) (Event.width k) (owner_lt k y) d hw
  rw [h] at hy
  exact hoff (Fin.ext (blk_unique hy hs))

theorem off_blk_step (k : Fin 3) (x y : Ticket) (d : ℕ) (hw : Event.width k * 2 ^ (d + 1) ≤ 2049)
    (hoff : (Event.path k y).site 0 ≠ (Event.path k x).site 0) (b : Bool) (s : Site)
    (hs : Blk ((Event.path k x).site 0).val (d + 1) s) : step ((Event.path k y).site d) b ≠ s := by
  intro h
  have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
  have hy := blk_path (Event.path k y) (Event.width k) (owner_lt k y) d
    (le_trans (Nat.mul_le_mul_left _ hpow) hw)
  have hy' := blk_step hy (le_trans (Nat.mul_le_mul_right _ (owner_lt k y)) hw) b
  rw [h] at hy'
  exact hoff (Fin.ext (blk_unique hy' hs))

#print axioms off_blk_site
#print axioms off_blk_step
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
