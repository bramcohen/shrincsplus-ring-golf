import Uniform2754RimArithmeticFusionDot
import Uniform2754RimArithmeticScaleAdaptiveSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

def key {α : Type} (n : ℕ) (g : ℕ → α) :=
  Nat.rec (motive := fun _ => α) (g 0) (fun k _ => g k) (n+1)

theorem key_eq {α : Type} (n : ℕ) (g : ℕ → α) : key n g = g n := rfl

def fits (n w : ℕ) (Q : ℕ → Data) :=
  (List.range (n+1)).all fun b => decide (safe w (n-b) (Q b).2)

theorem fits_ok {n w : ℕ} {Q : ℕ → Data} (e : fits n w Q = true)
    (d b : ℕ) (h : d+b ≤ n) : safe w d (Q b).2 := by
  have g : safe w (n-b) (Q b).2 :=
    of_decide_eq_true (List.all_eq_true.mp e b (List.mem_range.mpr (by omega)))
  apply le_trans _ g
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (by unfold Reduced.width; omega)) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (by omega)) _)) _

def rank (w : ℕ) (p : Pattern) (c f : ℕ) :=
  Reduced.fold w c f (Reduced.quickRanks p)

theorem rank_eq (w : ℕ) (p : Pattern) (c f : ℕ) :
    rank w p c f = packedRanks p c f (2^w) := by
  rw [rank,Reduced.fold_eq,Reduced.quickRanks_eq,readRanks_eq]

def one (n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data) (c f b : ℕ) :=
  (32400:ℤ)^(n-c-f) * extract w n (c+f) (K c f) (Q b)

def run (n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data) (c h : ℕ) :=
  ((List.range (h+1)).map fun f => (h.choose f:ℤ) *
      key c fun i => key f fun k => key (h-k) fun b => one n w K Q i k b).sum

theorem run_eq {n w : ℕ} {p : Pattern} {K : ℕ → ℕ → ℕ} {Q : ℕ → Data} {q : ℕ → Seq}
    (hp : p.length = 4) (hk : ∀ c f, c+f ≤ n → K c f = packedRanks p c f (2^w))
    (hq : ∀ b, b ≤ n → Valid (2^w) n (fun i => q i b) (Q b))
    (hs : fits n w Q = true) (c h : ℕ) (hc : c+h ≤ n) :
    run n w K Q c h = Adaptive.piece (Adaptive.full n) p c q h := by
  simp only [run,key_eq,one,Adaptive.piece,Adaptive.full]
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  have := List.mem_range.mp hf
  rw [hk c f (by omega),product_ok hp (by omega : c+f ≤ n)
    (hq (h-f) (by omega)) (fits_ok hs _ _ (by omega))]

theorem message_eq (A : ℕ) (L : Pool.Hist (Cut × ℕ)) (T : Moments) (i b : ℕ) :
    Pool.merge A T L i b = Adaptive.message L A T i b := by
  rw [Pool.merge_eq]
  simp only [Adaptive.message,Adaptive.conv,Adaptive.powers,mul_right_comm (_:ℤ) (T _ _ _) _]

#print axioms run_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
