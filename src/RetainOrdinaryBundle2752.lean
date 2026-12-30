import RetainOrdinaryShift2752
import RetainOrdinaryColumns2752
import RetainRankMass2752

namespace RetainPacked2752.OrdinaryGate
open Finset RetainBatch2752
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Sweep (ordinary_columns)
set_option autoImplicit false
set_option maxHeartbeats 900000

def key (x : Output) : Output := (x.1, {x.2 with z := 0, tz := 0})

def keep (q : ℕ) (x : Output) : Prop :=
  x.2.k + x.2.x + x.2.y + x.2.z ≤ q ∧ x.2.tz < 4 ∧ (x.2.z = 0 → x.2.tz = 0)

instance (q : ℕ) (x : Output) : Decidable (keep q x) := by
  unfold keep
  infer_instance

def encoded (q : ℕ) (x : Output) : Batch (Output × ℕ) :=
  if keep q x then [((key x, x.2.z * 4 + x.2.tz), 1)] else []

def rest (u d q : ℕ) (x : Output) :=
  if keep q x then [] else regularGood u d q x

def len (q : ℕ) (x : Output) := (openings x.2 q + 1) * 4

def tariff (u d q : ℕ) (F : Column → ℕ) (x : Output) (j : ℕ) :=
  if j / 4 = 0 ∧ j % 4 ≠ 0 then 0 else
    value F (regularColumns u d q (x.1, {x.2 with z := j / 4, tz := j % 4}))

def family (u d q : ℕ) (x : Output) (V : Vec) :=
  let w := fun z t => V (z*4+t)
  let bits := (shiftWord x.2 w u d q 0).log2 + 1
  let word := shiftWord x.2 w u d q bits
  columns q x.2 x.1 true (fun r => read bits r word)

theorem blocks (f : ℕ → ℕ) (n : ℕ) :
    add f (n*4) = ∑ z ∈ range n, ∑ t ∈ range 4, f (z*4+t) := by
  induction n with
  | zero => simp [add]
  | succ n ih =>
    rw [sum_range_succ, Nat.succ_mul]
    simp only [add, ih, sum_range_succ, sum_range_zero, zero_add]
    ac_rfl

theorem digits (bits word : ℕ) :
    (fun r => read bits r word) = _root_.Alias29.Radix.unpack (2^bits) word := by
  funext r
  simp only [read, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  induction r generalizing word with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ r ih =>
    rw [_root_.Alias29.Radix.unpack, ← ih, Nat.div_div_eq_div_mul, pow_succ']

theorem family_eq (u d q : ℕ) (F : Column → ℕ) (x : Output) (V : Vec) :
    value F (family u d q x V) = dot (tariff u d q F x) V (len q x) := by
  unfold family
  simp only [shiftWord_eq, pow_zero, one_pow]
  rw [digits, ordinary_columns _ _ _ _ _ _ Nat.lt_log2_self, dot, len, blocks]
  refine sum_congr rfl fun z _ => ?_
  have e (t : ℕ) (ht : t < 4) :
      tariff u d q F x (z*4+t) = if z = 0 ∧ t ≠ 0 then 0 else
        value F (regularColumns u d q (x.1, {x.2 with z := z, tz := t})) := by
    rw [tariff, show (z*4+t)/4 = z by omega, show (z*4+t)%4 = t by omega]
  by_cases hz : z = 0
  · subst z
    simp [sum_range_succ, tariff]
  · simp only [if_neg hz]
    exact sum_congr rfl fun t ht => by rw [e t (mem_range.mp ht), if_neg (by simp [hz])]

theorem encoded_eq (u d q : ℕ) (F : Column → ℕ) (x : Output) :
    value (cell (tariff u d q F) (len q)) (encoded q x) + value F (rest u d q x) =
      value F (regularGood u d q x) := by
  by_cases h : keep q x
  · have hg : inRange q x = true := decide_eq_true h.1
    obtain ⟨hr,ht,hz⟩ := h
    have hi : x.2.z * 4 + x.2.tz < len q (key x) := by
      simp only [len, key, openings]
      omega
    simp only [encoded, rest, if_pos (show keep q x from ⟨hr,ht,hz⟩), value, cell, if_pos hi,
      regularGood, if_pos hg, one_mul, tariff]
    rw [show (x.2.z*4+x.2.tz)/4 = x.2.z by omega, show (x.2.z*4+x.2.tz)%4 = x.2.tz by omega,
      if_neg (by exact fun h => h.2 (hz h.1))]
    rfl
  · simp [encoded, rest, h, value]

def collectOld (u d q : ℕ) (xs : Batch Output) :=
  bundle stateIndex 27 (family u d q) (expand (encoded q) xs) ++ expand (rest u d q) xs

theorem collectOld_eq (u d q : ℕ) (F : Column → ℕ) (xs : Batch Output) :
    value F (collectOld u d q xs) = value F (expand (regularGood u d q) xs) := by
  rw [collectOld, append_eq, bundle_eq _ _ _ _ _ _ _ (family_eq u d q F),
    expand_eq, expand_eq, expand_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [value]
    rw [add_add_add_comm, ← Nat.mul_add, encoded_eq, ih]

end RetainPacked2752.OrdinaryGate
