import Alias29ColumnJointKeys
import Alias29RootMiss
namespace Alias29.Shortage.Keys
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
section
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Alt131 Alias29.SearchCost
open scoped Classical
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

open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal Classical
variable {D : Finset Query} {A K : Type} [Fintype A] {keys : ProbComp K}
    {lower : K → ProbComp (Seed D)} {d : Nat}
theorem projectJoint (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (f : K → Finset A) (g : Seed D → Finset A)
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t)
    (hd : 0 < d) (tests : ∀ sk i, Test (fun t => g (sk,t)) d i) (k : Nat) :
    Joint keys f d k := by
  intro s hs
  have e : Pr[fun z => s ⊆ g z | original D] = Pr[fun z => s ⊆ f z | keys] := by
    rw [probEvent_eq_ev_ind,probEvent_eq_ev_ind,←ev_congr_S prior,expectedValue_bind]
    apply congrArg (expectedValue keys)
    funext x
    calc
      _ = expectedValue (lower x) (fun _ => ind (s ⊆ f x)) := by
        apply le_antisymm <;> apply expectedValue_mono_of_support <;> intro y hy <;> rw [eq x y hy]
      _ = _ := ev_const _ _
  rw [← e]
  exact joint g hd tests k s hs

structure Forest (g : Seed D → Failures) where
  leaf : ∀ sk i, Row (fun t => (g (sk,t)).leaf) 0 i
  branch : ∀ sk i, Row (fun t => (g (sk,t)).branch) 1 i
  suffix : ∀ sk i, Row (fun t => (g (sk,t)).suffix) 2 i
  top : ∀ sk i, Row (fun t => (g (sk,t)).top) 3 i

theorem laws (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (f : K → Failures) (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t)
    (w : Forest g) : Laws keys f where
  h0 := projectJoint prior (fun x => (f x).leaf) (fun z => (g z).leaf)
    (fun x t h => congrArg Failures.leaf (eq x t h)) (by decide) (fun sk i => (w.leaf sk i).test) 110
  h1 := projectJoint prior (fun x => (f x).branch) (fun z => (g z).branch)
    (fun x t h => congrArg Failures.branch (eq x t h)) (by decide) (fun sk i => (w.branch sk i).test) 58
  h2 := projectJoint prior (fun x => (f x).suffix) (fun z => (g z).suffix)
    (fun x t h => congrArg Failures.suffix (eq x t h)) (by decide) (fun sk i => (w.suffix sk i).test) 3
  h3 := projectJoint prior (fun x => (f x).top) (fun z => (g z).top)
    (fun x t h => congrArg Failures.top (eq x t h)) (by decide) (fun sk i => (w.top sk i).test) 1
  h4 := projectJoint prior (fun x => (f x).branch) (fun z => (g z).branch)
    (fun x t h => congrArg Failures.branch (eq x t h)) (by decide) (fun sk i => (w.branch sk i).test) 121
  h5 := projectJoint prior (fun x => (f x).suffix) (fun z => (g z).suffix)
    (fun x t h => congrArg Failures.suffix (eq x t h)) (by decide) (fun sk i => (w.suffix sk i).test) 13
  h6 := projectJoint prior (fun x => (f x).top) (fun z => (g z).top)
    (fun x t h => congrArg Failures.top (eq x t h)) (by decide) (fun sk i => (w.top sk i).test) 6
#print axioms laws
end
end Alias29.Shortage.Keys
