import Uniform2754OrderedGapIndexEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}

def invoice (u a s m : ℕ) (i : Bool) (w : Paired.Window) (v : ℕ → ℕ) (A : ℕ → ℕ → ℕ) :=
  _root_.Uniform2754.Small.Packed.Columns.scatter s m
    (_root_.Uniform2754.Small.Packed.Columns.word _root_.Uniform2754.Small.Packed.Columns.base s m
      (fun p j => v j * A j p))
    (fun p => _root_.Alias29.Radix.encode _root_.Uniform2754.Small.Packed.Columns.base
      (Book.offset w.k m) (Book.item u a w.k (fresh w) i m p))

def amount (k X r : ℕ) (z : Port) (d : ℕ) :=
  if d ≤ k+r then _root_.Uniform2754.Small.Packed.limb
    _root_.Uniform2754.Small.Packed.Columns.base X (Book.port k r d z.1 z.2) else 0

theorem outside {r d : ℕ} (hd : w.k+r < d) (hn : d ≤ n) (z : Port) (f : ℕ → ℚ) :
    flows n u a m i w f z d r = 0 := by
  unfold flows
  refine sum_eq_zero fun p _ => ?_
  unfold laneCost
  split
  · have e : fullKernel u a n w.k i z d p (r-p) = 0 := by
      unfold fullKernel Arrival.transformed
      refine sum_eq_zero fun j hj => ?_
      have := mem_range.mp hj
      rw [flow_vanish _ _ _ _ _ _ _ _ _ (by omega) hn,mul_zero]
    rw [e,mul_zero,mul_zero]
  rw [mul_zero]

theorem invoice_bound (hu : Width u) (ha : a < 11)
    (fit : Bounded s m (fun p j => v j * A j p))
    (top : ∀ j < s, ∀ p < m, headPart n u a (W j) p ≤ Directed.head p (A j p))
    (hw : Within u a w.k i m) (hy : fresh w ≤ 128)
    (lim : w.k+m ≤ 25) (pop : w.k+m ≤ n+1)
    {r d : ℕ} (hr : r < m) (z : Port) (hd : d ≤ n) :
    flows n u a m i w (column (range s) (fun j => Directed.state (v j)) W n u a) z d r ≤
      Directed.bill (amount w.k (invoice u a s m i w v A) r z d) := by
  by_cases e : d ≤ w.k+r
  · rw [amount,if_pos e]
    apply lane_bound hu ha fit top (K:=Book.item u a w.k (fresh w) i m)
      (fun _ hp _ hj => item_size hy hw hp hj)
      (Book.port_range w.k m r d z.1 z.2 hr e).1
    intro p _ hp
    exact whole_item hu ha hr hp e (by omega) (by omega) _ _
  rw [outside (not_le.mp e) hd,amount,if_neg e]
  simp [Directed.bill]

def retain (eps x : ℕ) := decide (eps < x)

def debit (eps x : ℕ) :=
  if retain eps x then Book.rounded x (2^129) else x

theorem debit_bound (eps x : ℕ) :
    if retain eps x then x ≤ debit eps x * 2^129 else x ≤ debit eps x := by
  unfold debit
  split
  · change x ≤ (x+2^129-1)/2^129 * 2^129
    rw [mul_comm]
    have := Nat.mod_add_div (x+2^129-1) (2^129)
    have := Nat.mod_lt (x+2^129-1) (by decide : 0 < 2^129)
    omega
  exact le_rfl

def posted (n eps X : ℕ) (w : Paired.Window) (r : ℕ) (z : Port) (d : ℕ) :=
  let x := amount w.k X r z d
  carry n (Single.scatter w n (w.k+r) d z.2) z.1 (debit eps x) (retain eps x)

theorem invoice_step {P : Policy} (eps : ℕ) (hu : Width u) (ha : a < 11)
    (same : ∀ j ∈ range s, forget (W j) = w)
    (plan : ∀ j ∈ range s, P a i (W j) = some m)
    (fit : Bounded s m (fun p j => v j * A j p))
    (top : ∀ j < s, ∀ p < m, headPart n u a (W j) p ≤ Directed.head p (A j p))
    (hw : Within u a w.k i m) (hy : fresh w ≤ 128)
    (lim : w.k+m ≤ 25) (pop : w.k+m ≤ n+1) :
    Step n u a P (incoming (range s) (fun j => Directed.state (v j)) W i)
      (fun F D =>
        (∑ r ∈ range m, ∑ z : Port, ∑ d ∈ range (n+1),
          posted n eps (invoice u a s m i w v A) w r z d F D) +
        ∑ j ∈ range s, Directed.state (v j) * remainder n u a (W j) m D) := by
  let cost := amount w.k (invoice u a s m i w v A)
  apply billed_step same plan (fun r z d => debit eps (cost r z d))
    (fun r z d => retain eps (cost r z d))
  intro r hr z d hd
  exact ⟨cost r z d,invoice_bound hu ha fit top hw hy lim pop hr z hd,debit_bound eps _⟩
#print axioms invoice_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
