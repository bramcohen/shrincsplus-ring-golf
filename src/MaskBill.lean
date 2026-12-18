import StageAlphabet
import TopMask
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable (i : Fin 31) (x : Phys) (seven : Bool) (t : Fin 14) (w : Kernel)
variable (u : Step) (d : Shifts 14) (a : Item i x) (S : Finset (Item i x))
def newSet (b : Item i x) := R x (paths i x b) t
def maskGroup (M : Finset (Fin (load i))) := S.filter fun b => newSet i x t b=M
def costKey (M : Finset (Fin (load i))) :=
  (if M.card=u.triggers then weight (pairRate x (paths i x a) seven t) (eligible x (paths i x a) t) M
    else 0) * w.edge t u.input.k u.triggers u.output (d t)

theorem payMask (hw : realized x seven (load i) w) (M : Finset (Fin (load i)))
    (key : Set.InjOn (blockKey i x t) S)
    (act : ∀ c ∈ S, commonBefore i x a c t)
    (step : ∀ c ∈ S, lane x (paths i x c) t=u) (ha : a∈S) :
    (∑ b ∈ maskGroup i x t S M, localWeight x seven i b d t) ≤
      costKey i x seven t w u d a M := by
  rcases (maskGroup i x t S M).eq_empty_or_nonempty with z | ⟨b,hb⟩
  · rw [z,sum_empty,costKey,←maskRate]
    apply mul_nonneg _ (w.pos _ _ _ _ _)
    split
    · exact prod_nonneg (fun j _ => factorNN _ _ _ _ _ _)
    · exact le_rfl
  have sub : maskGroup i x t S M ⊆ S := filter_subset _ _
  have fix (c) (m : c∈maskGroup i x t S M) : R x (paths i x c) t=M := (mem_filter.mp m).2
  have disj : Disjoint (K x (paths i x a) t) M := by
    rw [commonK _ _ _ _ _ (act b (sub hb)) _ le_rfl t.isLt,←fix b hb]
    exact disjoint_left.mpr (fun _ k p => (mem_sdiff.mp p).2 k)
  have early : t.val<2 → M=∅ := fun p => (fix b hb).symm.trans (emptyTop x _ _ p)
  obtain ⟨α,m,fit⟩ := hw t _ _ disj early
  have h := asCover x seven t i a _ M α (fun c z => act c (sub z)) fix m
  have out (c) (p : c∈maskGroup i x t S M) :
      (K x (paths i x c) (t.val+1)).card=u.output := congrArg Step.output (step c (sub p))
  letI : ∀ j, Fintype (α.A j) := α.finite
  have lim := embedBound _ _ _ _ _ _ _ _ _ _ h d u.output (key.mono sub) out
  have kr : (K x (paths i x a) t).card=u.input.k := congrArg (fun y : Step => y.input.k) (step a ha)
  have mr : M.card=u.triggers :=
    (congrArg Finset.card (fix b hb)).symm.trans (congrArg Step.triggers (step b (sub hb)))
  have e := fit u.output (d t)
  rw [kr,mr] at e
  rw [costKey,if_pos mr,←maskRate]
  exact lim.trans (mul_le_mul_of_nonneg_left e (prod_nonneg (fun j _ => factorNN _ _ _ _ _ _)))

theorem payAll (hw : realized x seven (load i) w) (target : ordinaryTarget x seven)
    (key : Set.InjOn (blockKey i x t) S)
    (act : ∀ c ∈ S, commonBefore i x a c t)
    (step : ∀ c ∈ S, lane x (paths i x c) t=u) (ha : a∈S) :
    (∑ b ∈ S, localWeight x seven i b d t) ≤ stepFee (load i) seven w t u (d t) := by
  have mp : ∀ b ∈ S, newSet i x t b ∈ (eligible x (paths i x a) t).powerset := by
    intro b hb
    rw [(fixedBins x seven t i a b (act b hb)).1]
    exact mem_powerset.mpr (eligibleTrigger _ _ _ t.isLt target)
  rw [←sum_fiberwise_of_maps_to mp]
  refine le_trans (sum_le_sum (fun M _ => payMask i x seven t w u d a S hw M key act step ha)) ?_
  unfold costKey
  rw [←sum_mul,stepFee,capAt,←congrArg Step.input (step a ha)]
  exact mul_le_mul_of_nonneg_right (budget _ _ _ _ t.isLt target _) (w.pos _ _ _ _ _)

#print axioms payAll
end
end Short2755.Primary.Trio.Track.Block
