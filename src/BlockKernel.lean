import BlockLane
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000

-- The rank transition is unscaled, with the factor 1024^(-r) included.
structure Kernel where
  edge : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  pos : ∀ t k r i d, 0 ≤ edge t k r i d

def lookup (l : Lane) (t : ℕ) : Step := l ⟨t%14,Nat.mod_lt _ (by decide)⟩
def choices (q t : ℕ) (a : State) : Finset Step :=
  (((range (q+1)) ×ˢ (range (q+1))).image (fun p => Step.mk a p.1 p.2)).filter
    (fun u => u.allowed q t)

theorem isChoice (q t : ℕ) (u : Step) (h : u.allowed q t) :
    u ∈ choices q t u.input := by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(u.triggers,u.output),?_,rfl⟩,h⟩
  rw [mem_product,mem_range,mem_range]
  obtain ⟨_,a,b⟩ := h
  simp only
  omega

def capAt (q : ℕ) (x : Step) (seven : Bool) (t : ℕ) :=
  x.input.coeff q t x.triggers seven

theorem capNN (q : ℕ) (x : Step) (seven : Bool) (t : ℕ) : 0 ≤ capAt q x seven t := by
  have u : ∀ n h y r, 0 ≤ poly (trigger t seven n h y) r := by
    intro n h y r
    have a : 0 ≤ recent t seven := by unfold recent; split_ifs <;> norm_num
    have b := monomial [] y _ a (by intro k;rw [poly];split <;> norm_num)
    have c := monomial _ h _ (by norm_num : (0:ℚ) ≤ 1/2) b
    have d := monomial _ n _ (oldAge t).1 c r
    simpa only [rates,trigger,dormant,recent,List.append_assoc,List.append_nil] using d
  exact u _ _ _ _

variable (q : ℕ) (seven : Bool) (w : Kernel) (last : ℕ → Curve)

def stepFee (t : ℕ) (u : Step) (d : ℕ) :=
  capAt q u seven t * w.edge t u.input.k u.triggers u.output d

theorem feeNN (t : ℕ) (u : Step) (d : ℕ) : 0 ≤ stepFee q seven w t u d :=
  mul_nonneg (capNN _ _ _ _) (w.pos _ _ _ _ _)

-- t is the zero-based stage and n the remaining number of transitions.
def dp : ℕ → ℕ → State → ℕ → ℚ
  | 0,_,a,j => last a.k j
  | n+1,t,a,j => ∑ u ∈ choices q t a, ∑ d ∈ range 54,
      stepFee q seven w t u d * dp n (t+1) (u.after q) (min 242 (j+d))

def eval (l : Lane) : ℕ → ℕ → State → ℕ → ℚ
  | 0,_,a,j => last a.k j
  | n+1,t,_,j => ∑ d ∈ range 54,
      stepFee q seven w t (lookup l t) d *
        eval l n (t+1) ((lookup l t).after q) (min 242 (j+d))

def Cohesive (S : Finset Lane) (t : ℕ) (a : State) :=
  (∀ l ∈ S, legal q l) ∧
  (∀ l ∈ S, t<14 → (lookup l t).input=a) ∧
  (∀ l ∈ S, ∀ r ∈ S, ∀ b : Fin 14, b.val < t → l b=r b)

theorem here (l : Lane) (t : ℕ) (h : t<14) : lookup l t = l ⟨t,h⟩ := by
  unfold lookup
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt h)

def restrictTo (S : Finset Lane) (t : ℕ) (u : Step) := S.filter fun l => lookup l t=u

theorem continueWith (S : Finset Lane) (t : ℕ) (a : State) (h : Cohesive q S t a)
    (u : Step) : Cohesive q (restrictTo S t u) (t+1) (u.after q) := by
  refine ⟨fun l p => h.1 l (mem_filter.mp p).1,?_,?_⟩
  · intro l p k
    obtain ⟨b,e⟩ := mem_filter.mp p
    rw [←e,here _ _ k,here _ _ (by omega)]
    exact (h.1 l b).2.2 ⟨t,by omega⟩
  · intro l p r z i k
    obtain ⟨b,e⟩ := mem_filter.mp p
    obtain ⟨c,f⟩ := mem_filter.mp z
    by_cases g : i.val<t
    · exact h.2.2 l b r c i g
    have w' : i.val=t := by omega
    subst t
    rw [here _ _ i.isLt] at e f
    exact e.trans f.symm

#print axioms continueWith
#print axioms capNN
end
end Short2755.Primary.Trio.Track.Block
