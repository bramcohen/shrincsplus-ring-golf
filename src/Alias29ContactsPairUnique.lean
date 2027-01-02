import Alias29ContactsPairScalar
import Alias29ContactsPairSim
import Alias29ContactsPairAverage
import Alias29ContactsPairOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10800
section
section
open Contacts Finset Paths PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) (n : ℕ) (seen : Bool)
theorem unfoldSample (a : Bucket n) :
    avg (fun x => Masks.ind (branch seen k n a x)) =
      avg (fun z => sampleMean k seen z a) := by
  rw [avgCongr (draw k),avgProd]
  apply congrArg avg
  funext z
  rw [avgProd,sampleMean]
  apply congrArg avg
  funext v
  rw [avgProd]

theorem occurrenceBound {mark : Marks (Fin n)} {Q : Core k → Quotes (Fin n)}
    (q : ∀ z, QuoteBound (Event.width k) (routeOf k z) mark (Q z)) :
    occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
    Load.unitCap k * avg (fun z => numerator (Event.width k) seen (Q z) /
       (Event.width k:ℚ)^n) := by
  rw [←branchPrice,occurrenceCost]
  simp_rw [unfoldSample k n seen]
  rw [avgTimes,swapAvg]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro z
  refine (fixedPrice k seen z n).trans ?_
  simpa only [Fintype.card_fin] using
    rootMean (routeOf k) Prod.fst (routeOf k z) (widthOK k) z.1.isLt (canonical k) (coreSize k)
      seen (q z)

#print axioms occurrenceBound
end

section
open Contacts Finset Paths
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H]
variable (u : ℕ) (mark : Marks H) (T : Bool → Local H)
def expected (n : ℕ) : Local H := average (fun x => cascade u mark T x n)

theorem expectedZero : expected u mark T 0 = average T := by
  funext i j g
  simp only [expected,average,cascade,avgProd (A:=Changes) (B:=Bool),avgConst]

theorem swapMean (i : Fin 11) (f : Coin → ℚ) :
    avg f = avg (fun d => avg (fun x : Coin => f (Function.update x.1 i d,x.2))) := by
  have e := avgCongr (swap i) (fun x => f x.2)
  rw [avgProd (A:=Bits 4) (B:=Coin),avgProd (A:=Bits 4) (B:=Coin)] at e
  change avg (fun _ : Bits 4 => avg f) = _ at e
  rw [avgConst] at e
  exact e

theorem expectedSucc (n : ℕ) (hn : n<11) (i j : Bool) (g : H → Status) :
    expected u mark T (n+1) i j g = avg (fun f =>
      linear u (11-(n+1)) f mark (expected u mark T n) i j g) := by
  let a : Fin 11 := ⟨11-(n+1),by omega⟩
  rw [expected,average,swapMean a]
  apply congrArg avg
  funext d
  rw [expected,←linearMean]
  apply congrArg avg
  funext x
  rw [cascade,independent u mark T x a d n (by unfold a;simp;omega)]
  change linear u a.val (word (Function.update x.1 a d,x.2) a.val) mark _ i j g = _
  simp only [word,dif_pos a.isLt,Fin.eta,Function.update_self]
  rfl

theorem averaged (Q : Quotes H)
    (zero : ∀ i j g, average T i j g ≤ Q 11 i j g)
    (step : ∀ b, b<11 → ∀ i j g,
      avg (fun f => linear u b f mark (Q (b+1)) i j g) ≤ Q b i j g)
    (n : ℕ) (hn : n≤11) (i j : Bool) (g : H → Status) :
    expected u mark T n i j g ≤ Q (11-n) i j g := by
  induction n generalizing i j g with
  | zero => rw [expectedZero];exact zero _ _ _
  | succ n ih =>
    rw [expectedSucc u mark T n (by omega)]
    apply le_trans _ (step _ (by omega) i j g)
    apply avgMono
    intro f
    apply increase
    rw [show 11-(n+1)+1=11-n by omega]
    exact ih (by omega)

#print axioms averaged
end

section
open Contacts Finset Paths Batch
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H]

def normalized (u : ℕ) (seen : Bool) (Q : Quotes H) :=
  numerator u seen Q / (u:ℚ)^Fintype.card H

theorem averageOwner (u : ℕ) (seen : Bool) (mark : Marks H) (T : Bool → Local H)
    (Q : Quotes H)
    (zero : ∀ i j g, average T i j g ≤ Q 11 i j g)
    (step : ∀ b, b<11 → ∀ i j g,
      avg (fun f => linear u b f mark (Q (b+1)) i j g) ≤ Q b i j g) :
    avg (fun x => normalized u seen (plan u mark T x)) ≤ normalized u seen Q := by
  simp only [normalized,numerator,avgDivide,avgSeries,avgTimes]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  exact mul_le_mul_of_nonneg_left
    (averaged u mark T Q zero step 11 (by decide) false seen (rootGroup K)) (by positivity)

theorem globalCoins (k : Fin 3) (f : Coin → ℚ) :
    avg (fun d => avg (fun z : Core k => f (takeChanges (z.2,d)))) = avg f := by
  have : Nonempty (Fin (Event.width k)) := ⟨⟨0,(Event.limits k).1⟩⟩
  rw [swapAvg,avgProd (A:=Fin (Event.width k)) (B:=Bits 44)]
  change avg (fun _ : Fin (Event.width k) => avg (fun x : Bits 44 => avg (fun d => f (takeChanges (x,d))))) = _
  rw [avgConst]
  rw [avgProd (A:=Changes) (B:=Bool)]
  exact meanChanges (fun c d => f (c,d))

structure Proof (u : ℕ) (mark : Marks H) (T : Bool → Local H) (Q : Quotes H) : Prop where
  valid : Valid u mark T
  zero : ∀ i j g, average T i j g ≤ Q 11 i j g
  step : ∀ b, b<11 → ∀ i j g,
      avg (fun f => linear u b f mark (Q (b+1)) i j g) ≤ Q b i j g

theorem combine (k : Fin 3) (n : ℕ) (seen : Bool) {mark : Marks (Fin n)}
    {T : Bool → Local (Fin n)} {Q : Quotes (Fin n)}
    (p : Proof (Event.width k) mark T Q) :
    occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
      Load.unitCap k * normalized (Event.width k) seen Q := by
  let u := Event.width k
  let f (x : Coin) := normalized u seen (plan u mark T x)
  have h (d : Bool) : occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
      Load.unitCap k * avg (fun z : Core k => f (takeChanges (z.2,d))) := by
    have q := occurrenceBound k n seen (Q:=fun z => plan u mark T (takeChanges (z.2,d)))
      (fun z => planBound mark T k z d p.valid)
    simpa only [f,normalized,Fintype.card_fin] using q
  have z := avgMono h
  rw [avgConst,avgTimes,globalCoins] at z
  exact z.trans (mul_le_mul_of_nonneg_left (averageOwner u seen mark T Q p.zero p.step) (Load.capPos _))

#print axioms combine
end

open Contacts Paths Finset
open scoped Classical
variable {H : Type} (r : H → Choice)
def edge (j : H) := (r j).shape.finalBit-1
def four (j : H) := (r j).radius=4 ∧ ∀ k, (r k).radius=4 → edge r j ≤ edge r k
def two (j : H) := ∃ h : ∃ k, (r k).radius=2, h.choose=j
def defer : Marks H := fun a j => decide (four a j ∨ two a j)

theorem isTwo (j : H) (e : two r j) : (r j).radius=2 := by
  obtain ⟨h,rfl⟩ := e
  exact h.choose_spec

theorem uniqueTwo (j k : H) (e : two r j) (f : two r k) : j=k := by
  obtain ⟨h,rfl⟩ := e
  obtain ⟨l,rfl⟩ := f
  rfl

theorem existsFour [Fintype H] (h : ∃ k, (r k).radius=4) : ∃ j, four r j := by
  let s := univ.filter (fun j => (r j).radius=4)
  obtain ⟨j,hj,least⟩ := exists_min_image s (edge r)
    (by obtain ⟨k,hk⟩ := h;exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)
  exact ⟨j,(mem_filter.mp hj).2,fun k hk => least k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

theorem safeDefer : safe (defer (H:=H)) := by
  intro a j
  refine ⟨(allPaid (a j)).1,?_⟩
  intro h p
  exact decide_eq_true (Or.inl ⟨h,fun k _ => by simp [edge,p]⟩)

def has (n : ℕ) := ∃ k, (r k).radius=n
def couponFactor (n : ℕ) : ℚ := if has r n then n else 1

theorem coupon (j : H) :
    cost g u b (defer r j) (r j) * (if four r j then (4:ℚ) else 1) *
      (if two r j then (2:ℚ) else 1) = cost g u b false (r j) := by
  by_cases e : four r j
  · have f : ¬two r j := fun h => by have := isTwo r j h;have := e.1;omega
    have v : (r j).shape ≠ .dark := by
      have t := e.1;cases h : r j with
      | muted i o z => simp [Choice.shape]
      | plain s => cases s <;> simp [Choice.radius,Run.wide,h] at t ⊢
    simp [defer,e,f,cost,v,prepaid,e.1]
  by_cases f : two r j
  · have t := isTwo r j f
    have v : (r j).shape ≠ .dark := by
      cases h : r j with
      | muted i o z => simp [Choice.shape]
      | plain s => cases s <;> simp [Choice.shape,Choice.radius,Run.wide,h] at t ⊢
    simp [defer,e,f,cost,v,prepaid,t]
  simp [defer,e,f]

variable [Fintype H]
theorem prodSingle (s : H → Prop) [DecidablePred s] (v : ℚ)
    (h : ∀ j k, s j → s k → j=k) :
    (∏ j, if s j then v else 1) = if ∃ j, s j then v else 1 := by
  split
  · rename_i t;obtain ⟨j,t⟩ := t
    rw [prod_eq_single j,if_pos t]
    · intro k _ e;exact if_neg (fun f => e (h k j f t))
    simp
  rename_i e
  exact prod_eq_one (fun j _ => if_neg fun f => e ⟨j,f⟩)

theorem productCoupon (g : H → Status) (u b : ℕ)
    (h : ∀ j k, four r j → four r k → j=k) :
    (∏ j, cost (g j) u b (defer r j) (r j)) * couponFactor r 4 * couponFactor r 2 =
      ∏ j, cost (g j) u b false (r j) := by
  have a : (∃ j, four r j) ↔ has r 4 := ⟨by rintro ⟨j,f⟩;exact ⟨j,f.1⟩, existsFour r⟩
  have c : (∃ j, two r j) ↔ has r 2 := by
    constructor
    · rintro ⟨j,e⟩;exact ⟨j,isTwo r j e⟩
    intro e;exact ⟨e.choose,e,rfl⟩
  have l := prodSingle (four r) 4 h
  have k := prodSingle (two r) 2 (uniqueTwo r)
  simp only [a] at l;simp only [c] at k
  simp only [couponFactor,Nat.cast_ofNat,←l,←k,←prod_mul_distrib,coupon]

#print axioms productCoupon
#print axioms safeDefer
end

open Contacts Paths Finset
open scoped Classical
variable {H : Type} {u b : ℕ} {f : Fin 4 → Bool} {g : H → Status} {m : Mask}

theorem plainSmall (r : Run) : (Choice.plain r).radius ≠ 4 := by
  simp [Choice.radius];split <;> decide

theorem outerOnly {s : Status} {l : Role} {r : Choice} (h : r ∈ offers s u b f l)
    (t : r.radius=4) :
    ∃ i, l=some (i,true) ∧ r.shape.finalBit-1=i.val := by
  cases l with
  | none =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact False.elim (plainSmall a t)
  | some x =>
    rcases x with ⟨i,o⟩
    rw [offers] at h;split at h
    · contradiction
    cases o
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      split at t
      · simp [Choice.radius] at t
      exact False.elim (plainSmall a t)
    simp [Choice.reserved] at h
    rcases h with rfl|rfl <;> exact ⟨i,rfl,by simp [Choice.shape,Run.finalBit]⟩

theorem forcedOuter {s : Status} {i : Fin 4} {r : Choice}
    (h : r ∈ offers s u b f (some (i,true))) : r.radius=4 := by
  rw [offers] at h;split at h
  · contradiction
  simp [Choice.reserved] at h
  rcases h with rfl|rfl <;> rfl

variable {a : Labeling m H} (x : Choices g u b f (role a))

theorem actualFour : has (picked x) 4 ↔ m.Nonempty := by
  constructor
  · rintro ⟨j,t⟩
    have q : picked x j ∈ offers (g j) u b f (role a j) := List.get_mem ..
    obtain ⟨i,h,_⟩ := outerOnly q t
    rw [role] at h;split at h
    · rename_i h0;exact ⟨_,h0.choose.1.property⟩
    contradiction
  rintro ⟨i,h⟩
  let j := a (⟨i,h⟩,true)
  refine ⟨j,?_⟩
  have q : picked x j ∈ offers (g j) u b f (role a j) := List.get_mem ..
  rw [show role a j = some (i,true) from roleAt a (⟨i,h⟩,true)] at q
  exact forcedOuter q

theorem locateFour (j : H) (t : (picked x j).radius=4) :
    ∃ i : ↥m, j = a (i,true) ∧ edge (picked x) j=i.val.val := by
  have q : picked x j ∈ offers (g j) u b f (role a j) := List.get_mem ..
  obtain ⟨i,h,p⟩ := outerOnly q t
  rw [role] at h;split at h
  · rename_i hy
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨hy.choose.1,by rw [←h.2];exact hy.choose_spec.symm,by rw [h.1];exact p⟩
  contradiction

theorem onlyFour (j k : H) (e : four (picked x) j) (t : four (picked x) k) : j=k := by
  obtain ⟨i,rfl,p⟩ := locateFour x j e.1
  obtain ⟨l,rfl,q⟩ := locateFour x k t.1
  have h := e.2 _ t.1
  have v := t.2 _ e.1
  have : i=l := Subtype.ext (Fin.ext (by omega))
  rw [this]
#print axioms onlyFour
#print axioms actualFour
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
