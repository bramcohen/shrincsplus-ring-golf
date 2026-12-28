import LateDirectJumpRun
import LateDirectGridRead
import LateDirectGrouped

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open _root_.Uniform2754.LateProduct.Fast Sparse
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 12000

def prices (P : Bank.Run.Prices) : Rates := ⟨P.fine,P.pool⟩

theorem pool_grid (u b n k E T : ℕ) :
    Bank.Run.poolGrid u b n k E T = Packed.value (Packed.pool u b n k (n-k)) E T := by
  change _ = product false E T _
  simp only [Packed.pool,append,replicate,Bank.Run.poolGrid]
  rfl

theorem tail_read (P : Bank.Table) (u b n : ℕ) (hb : b ≠ 0) (X : Bank.Run.Values)
    (i : Bool) (k c : ℕ) :
    Bank.Run.tail P u b n X i k c = pool P u b n (page X) i k c := by
  simp only [Bank.Run.tail,pool_grid,total_eq_run,times,pool,if_neg hb,Blend.weight,
    Blend.coeff,Packed.base,times_eq]
  congr 1
  funext d
  split
  · exact congrArg (_ * ·) (subtotal P (Bank.index u b) k d (page X) i)
  rfl

theorem gain_read (X : Bank.Run.Values) (j p y z ty tz : ℕ) :
    Bank.Run.gain X j p y z ty tz = Reuse.gain (page X) j p y z ty tz := by
  funext o a s
  simp only [Bank.Run.gain,Bank.Run.arg_eq,Reuse.gain,Reuse.arg_eq]
  rfl

theorem moved_read (n a : ℕ) (w : Bank.Run.State) (j p : ℕ) :
    Bank.Run.moved n a w j p = pack (shift n a (view w) j 0 0 p) := by
  by_cases h : p = 1
  · rw [Bank.Run.moved,shift,if_pos h,if_pos h]
    rfl
  by_cases g : p = 2
  · rw [Bank.Run.moved,shift,if_neg h,if_neg h,if_pos g,if_pos g]
    rfl
  rw [Bank.Run.moved,shift,if_neg h,if_neg h,if_neg g,if_neg g]
  rfl

theorem next_read (n b : ℕ) (X : Bank.Run.Values) (a : ℕ) (w : Bank.Run.State) :
    Bank.Run.next n b X a w = continuation n b (page X) a (view w) := by
  funext d
  simp only [Bank.Run.next,Bank.Run.arg_eq,gain_read,continuation,moved_read,pack]
  rfl

theorem back_read (n : ℕ) (X : Bank.Run.Values) (a : ℕ) (w : Bank.Run.State) :
    Bank.Run.back n X a w = fun d => (fallback n (page X) a (view w) d).pool := by
  funext d o s
  simp only [Bank.Run.back,Bank.Run.arg_eq]
  rfl

theorem inside_read (T : Bank.Table) (B R f k n b : ℕ) (X : Bank.Run.Values) (a : ℕ)
    (w : Bank.Run.State) :
    Bank.Run.inside T B R f k n b X a w =
      Bank.Run.inner T B R f k (Bank.Run.next n b X a w) := by
  funext d e
  simp only [Bank.Run.inside,Bank.Run.inner,Bank.Run.next,Bank.Run.arg_eq]

theorem outside_read (T : Bank.Table) (B R f k n : ℕ) (X : Bank.Run.Values) (a : ℕ)
    (w : Bank.Run.State) :
    Bank.Run.outside T B R f k n X a w =
      Bank.Run.outer T B R f k (Bank.Run.back n X a w) := by
  funext d
  simp only [Bank.Run.outside,Bank.Run.outer,Bank.Run.arg_eq]
  apply congrArg (Bank.Run.pair B R)
  apply congrArg (Bank.Run.subtotal T f k d)
  funext o s
  simp only [Bank.Run.back,Bank.Run.arg_eq]

theorem combined_read (P : Bank.Run.Prices) (u b n bits B R : ℕ) (X : Bank.Run.Values)
    (a : ℕ) (w : Bank.Run.State) :
    Bank.Run.combined P u b n bits B R X a w =
      combined P.fine P.pool u b n bits B R (Bank.Run.flat u b n a w bits)
        (Bank.Run.diagonal u b n a w bits) (page X) a (view w) := by
  simp only [Bank.Run.combined,Bank.Run.arg_eq,inside_read,outside_read,next_read,back_read]
  rfl

theorem raw_guard (P : Bank.Run.Prices) {u b : ℕ} (hu : Width u) (hb : b ≠ 0)
    (n C : ℕ) (X : Bank.Run.Values) (i : Bool) (a : ℕ) (w : Bank.Run.State) :
    Under C (raw (prices P) u b n (page X) i a (view w)) (Bank.Run.raw P u b n C X i a w) := by
  rw [Bank.Run.raw]
  dsimp only
  split
  · rename_i h
    obtain ⟨size,cap,small⟩ := h
    rw [combined_read,Bank.Run.arg_eq,tail_read _ _ _ _ hb]
    have hd := Packed.denPos hu b
    have ha : 0 < 16*Paths.radix b := Nat.mul_pos (by decide) (Paths.limits b).1
    have p := part P.fine P.pool (page X) (le_refl C) hb hd ha (input size cap)
      (R:=2^8192) small i
    rw [raw,cut,if_neg hb]
    exact p.add (Or.inl le_rfl)
  exact Or.inr le_rfl

theorem guarded (P : Bank.Run.Prices) {u b : ℕ} (hu : Width u) (hb : b ≠ 0)
    (n C : ℕ) (I X : Bank.Run.Values) :
    Covered (threshold u b n C) (jump (prices P) u b n (page I) (page X))
      (page (Bank.Run.step P u b n C I X)) := by
  constructor
  · intro i a w
    exact charge_under (u:=u) (b:=b) (n:=n) (I.fine i a (pack w))
      (raw_guard P hu hb n C X i a (pack w))
  intro i k
  apply Or.inl
  change Bank.Run.charge u b n (I.pool i k) (pool P.pool u b n (page X) i k 0) ≤
    Bank.Run.charge u b n (I.pool i k) (Bank.Run.tail P.pool u b n X i k 0)
  rw [tail_read _ _ _ _ hb]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
