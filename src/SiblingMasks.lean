import SiblingModel
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo

variable (i : Fin 31) (x : Phys) (seven : Bool) (t : Fin 14) (w : Kernel)
variable (u : Step) (d : Shifts 14) (a : Item i x) (S : Finset (Item i x))
theorem payMask (hi : layer i=0) (hw : realized x seven (load i) w) (M : Finset (Fin (load i)))
    (key : Set.InjOn (blockKey i x t) S)
    (act : ∀ c ∈ S, commonBefore i x a c t)
    (step : ∀ c ∈ S, pairedLane i x (paths i x c) t=u) (ha : a∈S) :
    (∑ b ∈ maskGroup i x t S M, localWeight i x seven b d t) ≤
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
      (ending x (paths i x c) t).card=u.output :=
    (endCount i x _ hi t).trans (congrArg Step.output (step c (sub p)))
  let : ∀ j, Fintype (α.A j) := α.finite
  have lim := embedBound _ _ _ _ _ _ _ _ _ _ h hi d u.output (key.mono sub) out
  have kr : (K x (paths i x a) t).card=u.input.k := congrArg (fun y : Step => y.input.k) (step a ha)
  have mr : M.card=u.triggers :=
    (congrArg Finset.card (fix b hb)).symm.trans (congrArg Step.triggers (step b (sub hb)))
  have e := fit u.output (d t)
  rw [kr,mr] at e
  rw [costKey,if_pos mr,←maskRate]
  exact lim.trans (mul_le_mul_of_nonneg_left e (prod_nonneg (fun j _ => factorNN _ _ _ _ _ _)))

theorem payAll (hi : layer i=0) (hw : realized x seven (load i) w) (target : ordinaryTarget x seven)
    (key : Set.InjOn (blockKey i x t) S)
    (act : ∀ c ∈ S, commonBefore i x a c t)
    (step : ∀ c ∈ S, pairedLane i x (paths i x c) t=u) (ha : a∈S) :
    (∑ b ∈ S, localWeight i x seven b d t) ≤ stepFee (load i) seven w t u (d t) := by
  have mp : ∀ b ∈ S, newSet i x t b ∈ (eligible x (paths i x a) t).powerset := by
    intro b hb
    rw [(fixedBins x seven t i a b (act b hb)).1]
    exact mem_powerset.mpr (eligibleTrigger _ _ _ t.isLt target)
  rw [←sum_fiberwise_of_maps_to mp]
  refine le_trans (sum_le_sum (fun M _ => payMask i x seven t w u d a S hi hw M key act step ha)) ?_
  unfold costKey
  rw [←sum_mul,stepFee,capAt,←congrArg Step.input (step a ha)]
  exact mul_le_mul_of_nonneg_right (budget _ _ _ _ t.isLt target _) (w.pos _ _ _ _ _)


#print axioms payAll
end
end Short2755.Primary.Trio.Track.Sibling
