import Alias29ColumnJointKeys
import Alias29RootMiss
namespace Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Alt131 Alias29.SearchCost
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option exponentiation.threshold 10000
variable {D : Finset Query} {A : Type}

abbrev Block (i : Nat) := Address (tr i) ⊕ Inp Node (tr i)
def parse (i : Nat) : (Block i → Ans) ≃ Space (tr i) :=
  (Equiv.sumArrowEquivProdArrow _ _ Ans).trans (Equiv.prodCongr (assign (tr i)) (Equiv.refl _))

structure Check (i : Nat) where
  t : Nat
  s : Finset Nat
  low : t < CT (layer i)
  range : ∀ n ∈ s, n < NX (layer i)
  size : s.card = NS (layer i)

theorem perTree {i : Nat} (hi : i < 7) (nt : i ≠ 3) (c : Check i)
    (g : (Block i → Ans) → Prop) [DecidablePred g]
    (h : ∀ v, g v → rootFail i c.t c.s (parse i v)) :
    umean (Block i → Ans) (fun v => if g v then 1 else 0) * ((2^B (layer i)-1:ℕ):ℚ) ≤ 1 := by
  have hp := root_fail hi nt c.low c.s (gate_hit hi c.low c.s c.range c.size)
  have hm : umean (Block i → Ans) (fun v => if g v then 1 else 0) ≤ pL (layer i) := by
    let score := fun p : Space (tr i) => if rootFail i c.t c.s p then (1:ℚ) else 0
    refine le_trans (b:=umean (Block i → Ans) (fun v => score (parse i v))) (avg_le ?_) ?_
    · intro v
      unfold score
      by_cases h1 : g v
      · rw [if_pos h1,if_pos (h v h1)]
      · rw [if_neg h1];split <;> norm_num
    · rw [umean_equiv (parse i) score]
      apply (Rat.cast_le (K:=ℝ)).mp
      unfold score
      rw [bridgePr (rootFail i c.t c.s)]
      exact hp
  have hp' := (miss_check i hi nt).2.2.2.2.2
  have he : (1:ℕ) ≤ 2^B (layer i) := Nat.succ_le_of_lt (by positivity)
  have hd : 0 < ((2^B (layer i)-1:ℕ):ℚ) := by
    have hb : 0 < B (layer i) := by unfold B; split <;> decide
    have ht : 1 < 2^B (layer i) := Nat.one_lt_pow hb.ne' (by decide)
    exact_mod_cast Nat.sub_pos_of_lt ht
  apply (le_div_iff₀ hd).mp
  rw [Nat.cast_sub he,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  exact hm.trans hp'

structure Row (bad : (D → Ans) → Finset A) (l : Nat) (a : A) where
  i : Nat
  hi : i < 7
  nt : i ≠ 3
  atLayer : layer i = l
  p : Placement D (Block i)
  c : (D → Ans) → Check i
  keep : ∀ x v b, b ≠ a → b ∈ bad (p.install x v) → b ∈ bad x
  fail : ∀ x v, a ∈ bad (p.install x v) → rootFail i (c x).t (c x).s (parse i v)

def Row.test {bad : (D → Ans) → Finset A} {l : Nat} {a : A} (r : Row bad l a) :
    Test bad (2^B l-1) a where
  J := Block r.i
  p := r.p
  other := r.keep
  one x := by
    simpa only [r.atLayer] using perTree r.hi r.nt (r.c x) (fun v => a ∈ bad (r.p.install x v)) (r.fail x)
#print axioms Row.test
end
end Alias29.Shortage.Keys
