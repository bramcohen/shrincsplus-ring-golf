import FlowShift
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable (c : Table) (q : ℕ) (b : Bool)

def initial : Row Before where
  support := (range (q+1)).image fun k => (initialState k,0)
  amount := fun a => c.start b a.1.k

def run : ℕ → Row Before
  | 0 => initial c q b
  | t+1 => move c q b t (run t)

theorem runStep (t : ℕ) (h : t ≤ 14) :
    direction b (amountAt c q b 14 0 (initial c q b))
      (amountAt c q b (14-t) t (run c q b t)) := by
  induction t with
  | zero => cases b <;> exact le_rfl
  | succ t ih =>
    have hn : 14-t=14-(t+1)+1 := by omega
    have u := ih (by omega)
    rw [hn] at u
    exact compose _ _ _ _ u (shiftLink c q b _ t (by omega) _)

def terminalCost (a : Before) := c.finish b a.1.k (if b then a.2 else 0)

def result (v : Row Before) :=
  ∑ a ∈ v.support, bump c.scale b (v.amount a) (terminalCost c b a)

theorem terminalStep (v : Row Before) :
    direction b (amountAt c q b 0 14 v) (decode c.scale (result c b v)) := by
  have e (a : Before) :
      future c q b 0 14 a.1 a.2 = decode c.scale (terminalCost c b a) := by
    cases b <;> rfl
  have d : decode c.scale (result c b v) =
      ∑ a ∈ v.support, decode c.scale (bump c.scale b (v.amount a) (terminalCost c b a)) := by
    simp only [result,decode,Nat.cast_sum,sum_div]
  rw [amountAt,funext e,d]
  cases b
  · exact sum_le_sum fun _ _ => (roundOut c.positive _ _).2
  · exact sum_le_sum fun _ _ => (roundOut c.positive _ _).1

theorem channel :
    direction b (∑ k ∈ range (q+1), startValue c b k * future c q b 14 0 (initialState k) 0)
      (decode c.scale (result c b (run c q b 14))) := by
  have e : amountAt c q b 14 0 (initial c q b) =
      ∑ k ∈ range (q+1), startValue c b k * future c q b 14 0 (initialState k) 0 := by
    unfold amountAt read
    simp only [initial]
    rw [sum_image]
    · rfl
    · intro i _ j _ h
      exact congrArg (fun p : Before => p.1.k) h
  rw [←e]
  exact compose _ _ _ _ (runStep c q b 14 le_rfl) (terminalStep c q b _)

def quotePrice : ℚ :=
  decode c.scale (result c false (run c q false 14)) -
    decode c.scale (result c true (run c q true 14))

theorem certified (seven : Bool) (w : Kernel) (f : ℕ → Curve) (h : Fits c q seven w f) :
    total q seven w f ≤ quotePrice c q := by
  apply (factored c q seven w f h).trans
  exact sub_le_sub (channel c q false) (channel c q true)

#print axioms channel
#print axioms certified
end
end Short2755.Primary.Trio.Track.Block.Flow
