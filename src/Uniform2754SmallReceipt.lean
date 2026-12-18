import Uniform2754SmallScalar
import Uniform2754ChainBinsReplay
namespace Uniform2754.Small
open Finset Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins ChainBins.Group Paired.ChainHistory
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H]

def size (s : H → Kind) (c : Kind) := (pool s c).card
def scalarTable (d : ℚ) (T : ℕ → ℚ) : Table H :=
  fun s _ => T (size s .center) * factor d (size s .one) (size s .two)
    (size s .fresh) (size s .older)

theorem sizes (s : H → Kind) :
    size s .free + size s .older + size s .fresh + size s .center +
    size s .one + size s .two = Fintype.card H := by
  simp only [size,pool,card_filter,←sum_add_distrib]
  apply Eq.trans _ (show (∑ _j : H, (1:ℕ)) = Fintype.card H by simp)
  apply sum_congr rfl; intro j _
  cases s j <;> simp

theorem size_perm (s : H → Kind) (e : Equiv.Perm H) (c : Kind) :
    size (s ∘ e) c = size s c := by
  simp only [size,pool,card_filter,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => if s j = c then 1 else 0)

theorem scalar_symm (d : ℚ) (T : ℕ → ℚ) :
    Symm (H:=H) (scalarTable d T) := by
  intro e s; funext i
  simp only [scalarTable,size_perm]

def fee (d : ℚ) (s : H → Kind) := (d^2)^(size s .one+size s .two)*d^(size s .fresh)

theorem scalar_nonneg {d : ℚ} {T : ℕ → ℚ} (hd : 1 ≤ d)
    (nonneg : ∀ k ≤ Fintype.card H, 0 ≤ T k) (s : H → Kind) (i : ℕ) :
    0 ≤ scalarTable d T s i := by
  have nd : 0 ≤ d := by linarith
  have hk := nonneg (size s .center) (by have := sizes s; omega)
  unfold scalarTable factor
  positivity

/-- One price per follower and combined eligible count suffices. The local
coverage hypothesis is independent of the backward maximization. -/
theorem scalar_step [DecidableEq H] (u b : ℕ) {d : ℚ} {T : ℕ → ℚ} {G : Table H}
    (rad : ℕ → ℕ → ℚ) (hd : 1 ≤ d) (hr : 0 ≤ rFee u b)
    (hs : Symm G) (ng : ∀ s i, 0 ≤ G s i)
    (nr : ∀ k ≤ Fintype.card H, ∀ i, 0 ≤ rad k i)
    (price : ∀ k ≤ Fintype.card H, ∀ j ≤ Fintype.card H-k,
      selected (rFee u b) 4 (Fintype.card H-k) j (rad k) ≤ T k*d^j)
    (cover : ∀ s, valid b s → ∀ i, i ≤ 65 →
      Cover u b s G i (waived (rad (size s .center)) (fee d s))) :
    Check u b (scalarTable d T) G := by
  intro s hv t i hi
  have bal := sizes s
  have hk : size s .center ≤ Fintype.card H := by omega
  apply (toRows hs ng (cover s hv i hi) t).trans
  exact scalar_price u b (size s .free) (size s .older) (size s .fresh)
    (size s .one) (size s .two) (Fintype.card H-size s .center)
    (by omega) hr hd (nr _ hk) (price _ hk _ (by omega))

#print axioms scalar_step
end
end Uniform2754.Small
