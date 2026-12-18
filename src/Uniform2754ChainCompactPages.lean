import Uniform2754ChainCompactEndState
import Uniform2754ChainGuardDyadic
namespace Uniform2754.ChainCompact.Page
open Uniform2754.Small
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 100000

/-- Fixed q and width, all depths. Global indices are supplied by the
directory. Indices into a depth are independent of that directory. -/
structure Store where
  tags : ℕ → ℕ → ℕ
  shape : ℕ → ℕ → ℕ → ℕ

def cap (q : ℕ) := min 9 q
def span (q b : ℕ) (s : Mix.State) :=
  if b < 3 then 0 else End.endWidth (cap q) s
def address (q b : ℕ) (s : Mix.State) (high : Bool) :=
  if b=0 then s.k
  else if b=1 then Mix.rank (cap q) ⟨0,0,s.k,s.x,s.y⟩
  else End.page (cap q) s (high && decide (3 ≤ b))
def code (p : Store) (q b : ℕ) (s : Mix.State) (high : Bool) :=
  p.tags b (address q b s high)
def tag (p : Store) (q b : ℕ) (s : Mix.State) (high : Bool) :=
  code p q b s high % 2^52
def shape (p : Store) (q b : ℕ) (s : Mix.State) (high : Bool) :=
  p.shape b s.k (slot (tag p q b s high))

def lane (p : Store) (q b : ℕ) (s : Mix.State) (high : Bool) (i : ℕ) :=
  value 20 (shape p q b s high) (tag p q b s high) i

def terminal (q : ℕ) (s : Mix.State) (i : ℕ) :=
  ChainGuard.dyadic q s.k (q-Mix.count s) s.w s.h i

def integer (p : Store) (q b : ℕ) (s : Mix.State) (i : ℕ) :=
  if b=11 then End.F * terminal q s i
  else End.line (span q b s) s.w (lane p q b s false i) (lane p q b s true i)

def price (p : Store) (q b : ℕ) (s : Mix.State) (i : ℕ) : ℚ :=
  if b=11 then (terminal q s i:ℚ)/End.S
  else blend (span q b s) s.w
    ((lane p q b s false i:ℚ)/End.S) ((lane p q b s true i:ℚ)/End.S)

def present (p : Store) (q b : ℕ) (s : Mix.State) (high : Bool) :=
  2^52 ≤ code p q b s high

def support (p : Store) (q b : ℕ) (s : Mix.State) : Prop :=
  s.k ≤ 8 ∧ Mix.count s ≤ cap q ∧
  (b=0 → s.x+s.y=0) ∧ (b≤1 → s.h=0) ∧ (b≤2 → s.w=0) ∧
  (b ≠ 11 → (s.w=0 ∨ s.w<span q b s → present p q b s false) ∧
    (0<s.w → present p q b s true))

instance (p : Store) (q b : ℕ) (s : Mix.State) : Decidable (support p q b s) := by
  unfold support present
  infer_instance

theorem range (q b : ℕ) (s : Mix.State) : span q b s ≤ 9 := by
  unfold span End.endWidth cap
  split <;> omega

theorem supported (p : Store) (q b : ℕ) (s : Mix.State) (h : support p q b s) :
    s.w ≤ span q b s := by
  unfold span End.endWidth
  have hw := h.2.2.2.2.1
  have hc := h.2.1
  unfold Mix.count at hc
  unfold End.used
  split <;> omega

theorem divide_blend (m w : ℕ) (a b d : ℚ) :
    blend m w a b / d = blend m w (a/d) (b/d) := by
  unfold blend
  split
  · rfl
  · ring

theorem as_price (p : Store) (q b : ℕ) (s : Mix.State) (i : ℕ) :
    (integer p q b s i : ℚ)/(End.F*End.S:ℕ) = price p q b s i := by
  have nz : (End.F:ℚ) ≠ 0 := by norm_num [End.F]
  unfold integer price
  split
  · rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ nz]
  rw [End.line_eq _ _ _ _ (range _ _ _),Nat.cast_mul,mul_div_mul_left _ _ nz,divide_blend]

theorem nonneg (p : Store) (q b : ℕ) (s : Mix.State) (i : ℕ) : 0 ≤ price p q b s i := by
  rw [←as_price]
  positivity

theorem first_width (q b : ℕ) (s : Mix.State) (h : b < 3) : span q b s = 0 := by
  simp [span,h]

#print axioms as_price
#print axioms supported
end Uniform2754.ChainCompact.Page
