import Uniform2754ChainCompactEndState
import Uniform2754ChainCompactMixBridge
namespace Uniform2754.ChainCompact.End
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins ChainBins.Group Paired.ChainHistory
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 100000

def asks (p : Data) (i : ℕ) := Mix.unitPrice (A*S) (charges p (ev i))

def offers (p : Data) (i : ℕ) : Rows := fun t l sw =>
  if sw then (special p (ev i):ℚ)/(A*S:ℕ)
  else asks p i l t / (hFee (spikeH l))^l

theorem local_eq (p : Data) (i l t : ℕ) : localPrice (offers p i) l t = asks p i l t := by
  have e : hFee (spikeH l)^l ≠ 0 := by unfold hFee;split <;> positivity
  simp only [localPrice,offers,Bool.false_eq_true,if_false,mul_div_cancel₀ _ e]

theorem delta_eq (p : Data) (i : ℕ) :
    delta (offers p i) = Mix.single (A*S) (charges p (ev i)) (special p (ev i)) := by
  simp [delta,offers,Mix.single,asks]

theorem grouped (p : Data) (lo : bundle p false = true) (up : bundle p true = true)
    (u b : ℕ) (hr : rFee u b = 1) (i w : ℕ) (hi : i < 66) (hw : w ≤ 4) :
    diagonal (4-w) w 2 (estimate u b (offers p i)) ≤ target p i w := by
  have cost : ∀ l ≤ 2, ∀ t ≤ 4-w+w, localPrice (offers p i) l t ≤ asks p i l t + 4^l*0 :=
    fun l _ t _ => by simp [local_eq]
  have c := price_bound u b (4-w) w 2 6 (offers p i) (asks p i) (fun _ => 0)
    (Mix.single (A*S) (charges p (ev i)) (special p (ev i)))
    (by omega) (by rw [hr]; norm_num) (fun _ => le_rfl) cost (delta_eq p i).le
  rw [hr,Nat.sub_add_cancel hw] at c
  exact c.trans (all_older p lo up i w hi hw)

theorem physical {H : Type} [Fintype H] [DecidableEq H]
    (p : Data) (lo : bundle p false = true) (up : bundle p true = true)
    (u b : ℕ) (hr : rFee u b = 1) (i w : ℕ) (hi : i < 66) (hw : w ≤ 4)
    (s : H → Kind) (G : Table H) (hf : (pool s .free).card = 4-w)
    (ho : (pool s .older).card = w) (hh : (pool s .fresh).card = 2)
    (symm : Symm G) (nz : ∀ v j, 0 ≤ G v j)
    (rows : Cover u b s G i (offers p i)) (t : H → Fin 4) :
    profile u b s t G i ≤ target p i w := by
  apply (toRows symm nz rows t).trans
  rw [Group.total,hf,ho,hh]
  exact grouped p lo up u b hr i w hi hw
#print axioms physical
end Uniform2754.ChainCompact.End
