import LateDirectBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2400000

structure Entry where
  flag : Bool
  age : ℕ
  state : Window

structure Index where
  count : ℕ
  buckets : ℕ
  first : ℕ
  second : ℕ
  offsets : ℕ → ℕ
  keys : ℕ → ℕ

def code (i : Bool) (a : ℕ) (w : Window) :=
  let tags := w.tx/2 + 2*(w.ty/2) + 4*(w.tz/2)
  i.toNat + 2*a + 8*w.k + 256*w.x + 8192*w.y + 262144*w.z + 8388608*tags

def Index.address (D : Index) (q : ℕ) :=
  let g := (q*D.first % 2147483647) % D.buckets
  ((q*D.second % 2147483647) + Bank.field D.offsets 14 g) % D.count

def Index.row (D : Index) (j : ℕ) : Entry :=
  let q := Bank.field D.keys 26 j
  let part := fun s m => (q >>> s) &&& m
  ⟨decide (part 0 1 = 1), part 1 3,
   ⟨part 3 31, part 8 31, part 13 31, part 18 31,
    2*part 23 1, 2*part 24 1, 2*part 25 1⟩⟩

structure Stored where
  idx : Index
  costs : ℕ → ℕ
  pool : ℕ → ℕ

def Stored.price (D : Stored) (n j : ℕ) :=
  unitSize n * Bank.decode (Bank.field D.costs 19 j)

def Stored.pooled (D : Stored) (n : ℕ) (i : Bool) (k : ℕ) :=
  if k ≤ n then
    let x := Bank.field D.pool 19 (2*k+i.toNat)
    if x = 0 then none else some (unitSize n * Bank.decode x)
  else none

def Stored.page (D : Stored) (n : ℕ) : SparseBound where
  fine i a w :=
    let j := D.idx.address (code i a w)
    let r := D.idx.row j
    if j < D.idx.count ∧ r.flag = i ∧ r.age = a ∧ r.state = w then some (D.price n j) else none
  pool := D.pooled n

def Stored.test (D : Stored) (R : Rates) (u b n C : ℕ) (I Y : Page) (j : ℕ) :=
  let r := D.idx.row j
  fineTest R u b n C I Y r.flag r.age r.state (D.price n j)

def Stored.poolTestAt (D : Stored) (R : Rates) (u b n C : ℕ) (I Y : Page) (i : Bool) (k : ℕ) :=
  match D.pooled n i k with
  | none => true
  | some v => poolTest R u b n C I Y i k v

theorem stored_checked {D : Stored} {R : Rates} {u b n C : ℕ} {I : Page} {T : SparseBound}
    (fine : ∀ j < D.idx.count, D.test R u b n C I (marked C T) j = true)
    (pool : ∀ i k, k ≤ n → D.poolTestAt R u b n C I (marked C T) i k = true) :
    Checked R u b n C I (D.page n) T := by
  constructor
  · intro i a w v h
    simp only [Stored.page] at h
    split at h
    · rename_i hx
      have f := fine _ hx.1
      simpa only [Stored.test, hx.2.1, hx.2.2.1, hx.2.2.2, Option.some.inj h] using f
    contradiction
  intro i k v h
  change D.pooled n i k = some v at h
  have hk : k ≤ n := by
    by_contra hn
    simp [Stored.pooled, hn] at h
  simpa only [Stored.poolTestAt, h] using pool i k hk

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
