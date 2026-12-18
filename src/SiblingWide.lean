import TwinJoint
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Shared RootIndividual
open Trio (chosen)
open Cert (exactMean)
private theorem avgSubWide {A : Type} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a - g a) = umean A f - umean A g := by
  unfold umean
  rw [sum_sub_distrib,sub_div]
theorem lawPosWide {n : ℕ} (hn : n ≤ 22) (nz : n ≠ 0) : 0 < secondLaw n := by
  have ok : ∀ k : Fin 23, k.val ≠ 0 → 0 < exactMean k.val := by decide +kernel
  have pos : 0 < exactMean n := ok ⟨n,by omega⟩ nz
  have a := Cert.actual n (by omega)
  change umean (Fin n → Guard) (fun z => ratio z) = exactMean n at a
  have h := umean_nonneg (A:=Fin n → Guard) (fun z => sq_nonneg (ratio z - exactMean n))
  simp only [sub_sq,umean_add,avgSubWide,umean_mul_right,umean_mul_left,umean_const,a] at h
  change 0 < umean (Fin n → Guard) (fun z => ratio z ^ 2)
  nlinarith only [h,sq_pos_of_pos pos]

theorem sideCeilingWide {z x : ℚ} {l : List Trio.Knot} {k n : ℕ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (h : x ≤ z * (l.map Trio.Knot.val).prod)
    (hn : n ≤ 22) (nz : n ≠ 0) : exactFee lawTrim x k n ≤ highSide z l k n := by
  have s := lawPosWide hn nz
  have low := Trio.feasible (Trio.meanNN k) (lawNN k) hx
  apply le_trans _ (gridPair (Trio.meanNN n) s (Trio.meanNN k) hz l (low.2.trans h))
  have hd := (repricing .equal).1
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (chosenMono (Trio.meanNN n) s hx h) low.1)
      (mul_nonneg (Trio.meanNN k) (Trio.meanNN n))) (by positivity)

theorem pairCeilingWide {z x : ℚ} {l : List Trio.Knot} {k n : ℕ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (h : x ≤ z * (l.map Trio.Knot.val).prod)
    (hn : k+n ≤ 22) : exactFee lawTrim x k n ≤ highPair z l k n := by
  unfold highPair
  split
  next a =>
    have e : exactMean 0 = 0 := by decide +kernel
    rcases a with e0|e0 <;> simp only [exactFee,e0,e,mul_zero,zero_mul,zero_div,le_refl]
  next a =>
    split
    · exact sideCeilingWide hz hx h (by omega) (by omega)
    · rw [show exactFee lawTrim x k n = exactFee lawTrim x n k by unfold exactFee; ring]
      exact sideCeilingWide hz hx h (by omega) (by omega)

theorem coveredCoinWide (i : Fin 31) (hi : load i ≤ 22) (p : Phys) (B : Helpers i)
    (R : Matrix (load i)) (z : ℚ) (l : List Trio.Knot) (H : ℕ) (cost : ℚ)
    (hz : 0 ≤ z) (h : joined i B R p ≤ z * (l.map Trio.Knot.val).prod)
    (hh : (contacts i p B).card ≤ H)
    (up : ∀ n ≤ H, coin n (highPair z l) ≤ cost) :
    fullScore i lawTrim p B R ≤ cost := by
  have hx : 0 ≤ joined i B R p := by
    unfold joined
    exact mul_nonneg (div_nonneg (ActiveCert.positive i) (by positivity))
      (prod_nonneg fun _ _ => umean_nonneg fun _ => by split <;> norm_num)
  have he := (contacts i p B).card_le_univ
  rw [Fintype.card_fin] at he
  apply le_trans _ (up _ hh)
  unfold fullScore exactCoin coin
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n hn
  have t := mem_range.mp hn
  exact mul_le_mul_of_nonneg_left (pairCeilingWide hz hx h (by omega)) (by positivity)
end
end Short2755.Primary.TrioCross
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable (i : Fin 31) (x : Phys) (hx : border x) (v : Helpers i)
theorem chargeWide (hi : layer i = 0) (small : load i ≤ 22)
    {g : Matrix (load i) → ℕ → ℚ} (h : Envelope i x v g) :
    umean (Helpers i) (fun B => umean (Matrix (load i)) (fun R => actual i x v R B)) ≤
    umean (Matrix (load i)) (fun R => polynomial i x hx v (g R)) := by
  rw [←commute (actual i x v)]
  apply umean_mono
  intro R
  apply le_trans _ (bothPaid i x hi hx v (g R) (h.nn R) (h.inc R))
  apply umean_mono
  intro B
  unfold actual
  split
  next a =>
    obtain ⟨z,l,hz,hb,up⟩ := h.cover R B a
    have m : (contacts i x B).card ≤ load i := by
      simpa using (contacts i x B).card_le_univ
    exact coveredCoinWide i small x B R z l _ _ hz hb le_rfl
      (fun n hn => (up n (hn.trans m)).trans (h.inc R hn))
  next => exact le_rfl

end
end Short2755.Primary.Trio.Track.Both
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable (i : Fin 31) (x : Phys)
attribute [local instance] prefixes

theorem familyBoundWide (hi : layer i = 0) (small : load i ≤ 22) (hx : border x)
    (g : Prefix i x → Matrix (load i) → ℕ → ℚ)
    (h : ∀ r, Envelope i x (rep i x r) (g r)) :
    siblingBill i x ≤ ∑ r : Prefix i x, umean (Matrix (load i)) (fun R =>
      polynomial i x hx (rep i x r) (g r R)) := by
  rw [recover i x hi]
  exact sum_le_sum fun r _ => chargeWide i x hx _ hi small (h r)

end
end Short2755.Primary.Trio.Track.Both
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
attribute [local instance] prefixes
variable (i : Fin 31) (x : Phys)
theorem wrapBoundWide (hi : layer i = 0) (small : load i ≤ 22) (hx : border x) :
    siblingBill i x ≤ wrapCost i x hx :=
  familyBoundWide i x hi small hx _ (fun _ => coverPrefix i x hi _)

end
end Short2755.Primary.Trio.Track.Both
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable (i : Fin 31) (x : Phys) (B : Helpers i)
variable (R : Matrix (load i))
theorem physicalWide (hi : load i ≤ 22) :
    fullScore i FullGuard.keep x B R ≤ fixed (select i x B) (last i x B) R slots 0 := by
  by_cases h : ∀ s, share i x B s (R s) ≠ 0
  · rw [evaluated i x B R h]
    apply coveredCoinWide i hi x B R (Trio.base i) (slots.map fun s => knot i x B s (R s) (h s))
      (contacts i x B).card _ (div_nonneg (ActiveCert.positive i) (by positivity)) _ le_rfl (fun n hn => runCover _ _ n _ hn)
    rw [joinedProduct]
    simp only [List.map_map,Function.comp_def,knot,bracketVal]
    rw [←List.prod_toFinset _ ordered.1,ordered.2]
  · push Not at h
    obtain ⟨s,t⟩ := h
    rw [dead i x B R s t _ (by rw [←List.mem_toFinset,ordered.2]; exact mem_univ _) 0]
    apply coveredCoinWide i hi x B R 0 [] (contacts i x B).card _ le_rfl _ le_rfl
    · intro n _
      simp [coin,highPair,highSide]
    · rw [joinedProduct,prod_eq_zero (mem_univ s) t,mul_zero,zero_mul]
end
end Short2755.Primary.Trio.Track.Sibling
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lowPos lastBit roll token priceOne
variable (i : Fin 31) (x : Phys) (B : Helpers i)
theorem averageCapWide (h : load i ≤ 22) :
    umean (Matrix (load i)) (fullScore i FullGuard.keep x B) ≤ value i x B := by
  unfold value
  rw [←series i x B _ 14 0 0 (by decide),orderAll,←columnDP _ _ _ ordered.1]
  exact umean_mono fun R => physicalWide i x B R h

theorem billCapWide (h : load i ≤ 22) (seven : Bool) (ht : ordinaryTarget x seven) :
    ordinaryBill i x seven ≤ bill i x seven := by
  unfold ordinaryBill bill
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right (max_le (valueNN _ _ _) (averageCapWide _ _ _ h))
  exact prod_nonneg fun j _ => (lawNN _).trans (recorded _ _ ht _)
end
end Short2755.Primary.Trio.Track.Sibling
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo
variable (i : Fin 31) (x : Phys)
theorem transferWide (hi : layer i=0) (small : load i ≤ 22) (seven : Bool) (w : Kernel)
    (target : ordinaryTarget x seven)
    (cost : ∀ l ∈ alternatives i x, ∀ d, weights i x seven l d ≤ tableWeight i seven w l d) :
    ordinaryBill i x seven ≤ Block.total (load i) seven w (lastCurve i) := by
  have ok (l) (hl : l ∈ alternatives i x) : legal (load i) l := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    exact legalPair i x _ hi target
  apply (billCapWide i x small seven target).trans
  apply le_trans _ (evaluate _ _ _ _ (positive i) _ ok)
  have e : bill i x seven = ∑ l ∈ alternatives i x, ∑ a ∈ group i x l, unitCost i x seven a :=
    (sum_fiberwise_of_maps_to (fun a h => mem_image_of_mem (pathOf i x) h) (unitCost i x seven)).symm
  rw [e]
  apply sum_le_sum
  intro l hl
  rw [grouped,tableIdentity]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (cost l hl d) (positive i _ _)
end
end Short2755.Primary.Trio.Track.Sibling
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

variable (i : Fin 31) (x : Phys) (seven : Bool) (w : Kernel)

theorem paysWide (hi : layer i=0) (h : load i ≤ 22) (hw : realized x seven (load i) w)
    (target : ordinaryTarget x seven) :
    ordinaryBill i x seven ≤ Block.total (load i) seven w (lastCurve i) :=
  transferWide i x hi h seven w target
    (fun l _ d => perShift i x seven w l d (stages i x seven w hi hw target l d))

end
end Short2755.Primary.Trio.Track.Sibling
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable (i : Fin 31)
theorem poolWide (hi : layer i=0) (small : load i ≤ 22) (f : Bool → ℚ)
    (reg : ∀ p, ¬Trio.exceptional p → ordinaryBill i p (aliasSide p) ≤ f (aliasSide p)) :
    TrioCross.amount i (allCoins FullGuard.keep i) ≤ combined i f (borderFee i) := by
  unfold TrioCross.amount allCoins
  simp_rw [umean_sum]
  apply blendMean i f (borderFee i)
  · intro p h
    rw [borderFee,dif_pos h]
    exact (siblingExact i p hi).le.trans (Both.wrapBoundWide i p hi small (atSeam p h))
  · intro p h
    exact (siblingExact i p hi).le.trans ((regularBound i p h).trans (reg p h))
end
end Short2755.Primary.Trio.Track.Sibling
namespace Short2755.Primary.Trio.Track.Sibling
open Windows Credit Coverage Finset TrioCross
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

theorem twinUpperWide (i : Fin 31) (hi : layer i=0) (small : load i ≤ 22) :
    TrioCross.amount i (allCoins FullGuard.keep i) ≤ twinAllowance i := by
  apply poolWide i hi small
  intro p h
  have t := targets p (aliasSide p) h (fun u => of_decide_eq_true u)
  exact paysWide i p _ _ hi small (pulseReady _ _ _ t) t
end
end Short2755.Primary.Trio.Track.Sibling
#print axioms Short2755.Primary.Trio.Track.Sibling.twinUpperWide
