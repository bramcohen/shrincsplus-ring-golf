import RoundedFlow
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

-- Factorized integer certificate for the two successive passes at each layer.
-- false tracks total mass upward, true tracks rank-specific credit downward.
structure Table where
  scale : ℕ
  positive : 0 < scale
  start : Bool → ℕ → ℕ
  link : Bool → ℕ → State → ℕ → ℕ
  shift : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  finish : Bool → ℕ → ℕ → ℕ

variable (c : Table)

theorem decodeNN (s n : ℕ) : 0 ≤ decode s n := by unfold decode; positivity

def toll (credit : Bool) (t : ℕ) (u : Step) (d : ℕ) :=
  decode c.scale (c.link credit t u.input u.triggers) *
    decode c.scale (c.shift credit t u.input.k u.triggers u.output d)

def bill : Dual where
  gross := fun t u => toll c false t u 0
  rebate := toll c true
  mean := fun k => decode c.scale (c.finish false k 0)
  saving := fun k j => decode c.scale (c.finish true k j)
  grossNN := fun _ _ => mul_nonneg (decodeNN _ _) (decodeNN _ _)
  rebateNN := fun _ _ _ => mul_nonneg (decodeNN _ _) (decodeNN _ _)
  meanNN := fun _ => decodeNN _ _
  savingNN := fun _ _ => decodeNN _ _

variable (q : ℕ) (seven : Bool) (w : Kernel) (f : ℕ → Curve)
def startValue (credit : Bool) (k : ℕ) := decode c.scale (c.start credit k)
def activeRows (q t : ℕ) (a : State) := (range (q+1)).filter fun r => a.accepts q t r 0

structure Fits : Prop where
  start : ∀ k ≤ q, startValue c true k ≤ startCount q k ∧ startCount q k ≤ startValue c false k
  terminal : ∀ k j, k≤q → j≤242 →
    f k j + decode c.scale (c.finish true k j) ≤ decode c.scale (c.finish false k 0)
  link : ∀ t, t<14 → ∀ a r, r ∈ activeRows q t a →
    decode c.scale (c.link true t a r) ≤ a.coeff q t r seven ∧
    a.coeff q t r seven ≤ decode c.scale (c.link false t a r)
  shift : ∀ t, t<14 → ∀ k r i, k+r≤q → i≤k+r →
    (∑ d ∈ range 54, w.edge t k r i d) ≤ decode c.scale (c.shift false t k r i 0) ∧
    (∀ d < 54, decode c.scale (c.shift true t k r i d) ≤ w.edge t k r i d)

theorem usable {q t : ℕ} {a : State} {u : Step} (h : u ∈ choices q t a) :
    u.triggers ∈ activeRows q t u.input ∧ u.input.k+u.triggers ≤ q ∧
    u.output ≤ u.input.k+u.triggers := by
  obtain ⟨m,n,p⟩ := (mem_filter.mp h).2
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),m,Nat.zero_le _,p⟩,by omega,n⟩

theorem dominate (h : Fits c q seven w f) : Dominates q seven w f (bill c) := by
  refine ⟨h.terminal,?_,?_⟩
  · intro t ht a u hu
    obtain ⟨ok,k,i⟩ := usable hu
    simp only [stepFee,←mul_sum]
    exact mul_le_mul (h.link _ ht _ _ ok).2 (h.shift _ ht _ _ _ k i).1
      (sum_nonneg fun d _ => w.pos _ _ _ _ d) (decodeNN _ _)
  · intro t ht a u hu d hd
    obtain ⟨ok,k,i⟩ := usable hu
    exact mul_le_mul (h.link _ ht _ _ ok).1 ((h.shift _ ht _ _ _ k i).2 d hd)
      (decodeNN _ _) (capNN q u seven t)

theorem factored (h : Fits c q seven w f) :
    total q seven w f ≤ dualPrice q (bill c) (startValue c false) (startValue c true) :=
  dualTotal q seven w f _ (dominate c q seven w f h) _ _
    (fun k m => (h.start k m).2) (fun k m => (h.start k m).1)
#print axioms factored
end
end Short2755.Primary.Trio.Track.Block.Flow
