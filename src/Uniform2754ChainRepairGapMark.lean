import Uniform2754ChainRepairGapStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
variable {k : Fin 3} {z : Core k} {F : Fee H} {Y : Bill H}
structure PackageOffer (k : Fin 3) (z : Core k) (b : ℕ) (F : Fee H) (Y : Bill H) : Prop where
  low : ∀ i a, 0 ≤ F i a
  high : ∀ i g, 0 ≤ Y i g
  transfer : ∀ i, Carries (routeOf k) Prod.fst (routeOf k z) b (F i) (Y i)

theorem carryTo (hb : b≤11) (o : PackageOffer k z b F Y) (d : Bool)
    (n : ℕ) (hn : n≤b) (i j : Bool) :
    Carries (routeOf k) Prod.fst (routeOf k z) (b-n)
      (priceTo (routeOf k z) b F n i)
      (unfoldTo (Event.width k) b (takeChanges (z.2,d)) Y n i j) := by
  have hu := widthOK k
  have hw : ((routeOf k z).site 0).val < Event.width k := z.1.isLt
  induction n generalizing i j with
  | zero =>
    rw [priceTo,Nat.sub_zero];exact o.transfer _
  | succ n ih =>
    let c := b-(n+1)
    have hc : c<11 := by unfold c;omega
    have t : c+1=b-n := by unfold c;omega
    intro S A M g old
    have e : stencil c (word (takeChanges (z.2,d)) c) = flipWord (routeOf k z) (4*c) := by
      rw [word,dif_pos hc];exact corrected k z d ⟨c,hc⟩
    rw [priceTo,unfoldTo,linear,advanceFee,sum_comm,mul_sum]
    unfold c at e; rw [e]
    apply sum_le_sum
    intro m _
    have v := ih (by omega) (pending m) (paid j m)
    rw [←t] at v
    exact carryStep hu hw hc m (needMask i m) defer safeDefer (priceToPos _ b o.low n _)
      (unfoldPos _ b _ o.high n _ _) v S A M g old


theorem packedSum (hb : b≤11) (o : PackageOffer k z b F Y) (d : Bool) :
    (∑ a : H → Core k, priceTo (routeOf k z) b F b false (routeOf k ∘ a)) ≤
      (2:ℚ)^(44*Fintype.card H) *
        numerator (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Y) := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet (routeOf k) (routeOf k z) K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (routeOf k (a j)).site 0=(routeOf k z).site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => priceTo (routeOf k z) b F b false (routeOf k ∘ a))
    (fun a => priceToPos _ _ o.low _ _ _)).trans ?_
  rw [numerator,mul_sum]
  apply sum_le_sum
  intro K _
  have t := carryTo hb o d b le_rfl false false
  rw [Nat.sub_self] at t
  have e := t _ _ _ _ (root z K)
  rw [exactRoot,mul_assoc] at e
  exact e


theorem packedCost (hb : b≤11) (o : PackageOffer k z b F Y) (d : Bool)
    (Z : Bill H) (h : ∀ i g, Restrict b g → Y i g ≤ Z i g) :
    avg (fun a : H → Core k => priceTo (routeOf k z) b F b false (routeOf k ∘ a)) ≤
      normalized (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Z) := by
  rw [avg,Fintype.card_fun,coreSize k,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_pow,←pow_mul]
  apply le_trans (div_le_div_of_nonneg_right (packedSum hb o d) (by positivity))
  rw [mul_comm ((Event.width k:ℚ)^_),mul_div_mul_left _ _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact move _ _ _ h b le_rfl _ _ _ (by rw [Nat.sub_self];exact Cut.initial K)

theorem assembleBoxes (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
    (P : Occurrence) (hp : ∀ a x, P k n a x → deepAt i k n a x)
    {T : Core k → Tail (Fin n)} {F : Core k → Fee (Fin n)}
    {Y : Core k → Bill (Fin n)} {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (h : Point k n b P T)
    (s : ∀ z, Residual b (T z) (F z))
    (o : ∀ z, PackageOffer k z b (F z) (Y z))
    (projection : ∀ z : Core k, ∀ d j g,
      Restrict b g → Y z j g ≤ U (takeChanges (z.2,d)) j g)
    (t : Table (Event.width k) b U Q) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  let u := Event.width k
  let f (x : Coin) := normalized u false (owner u b x (U x))
  have hb : b≤11 := by omega
  have v (d : Bool) : occurrenceCost P k n ≤
      Load.unitCap k * avg (fun z : Core k => f (takeChanges (z.2,d))) := by
    refine (ticketBound k n b i hi e P hp T F s h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro z
    exact packedCost hb (o z) d _ (projection z d)
  have y := avgMono v
  rw [avgConst,avgTimes,globalCoins] at y
  exact y.trans (mul_le_mul_of_nonneg_left (combineRoot t hb) (Load.capPos _))


theorem assembleMean (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
    (P : Occurrence)
    {T : Core k → Tail (Fin n)} {F : Core k → Fee (Fin n)}
    {Y : Core k → Bill (Fin n)} {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (h : avg (fun z => avg (fun a => avg (observedAt k n P z a))) ≤
      avg (fun z => avg (fun a : Fin n → Core k =>
        avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 (T z) false))))
    (s : ∀ z, Residual b (T z) (F z))
    (o : ∀ z, PackageOffer k z b (F z) (Y z))
    (projection : ∀ z : Core k, ∀ d j g,
      Restrict b g → Y z j g ≤ U (takeChanges (z.2,d)) j g)
    (t : Table (Event.width k) b U Q) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  let u := Event.width k
  let f (x : Coin) := normalized u false (owner u b x (U x))
  have hb : b≤11 := by omega
  have v (d : Bool) : occurrenceCost P k n ≤
      Load.unitCap k * avg (fun z : Core k => f (takeChanges (z.2,d))) := by
    rw [rearrange]
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    refine h.trans (avgMono fun z => le_trans (avgMono fun a => ?_) (packedCost hb (o z) d _ (projection z d)))
    simpa using ranks (routeOf k z) b (routeOf k ∘ a) hb (s z) b le_rfl false
  have y := avgMono v
  rw [avgConst,avgTimes,globalCoins] at y
  exact y.trans (mul_le_mul_of_nonneg_left (combineRoot t hb) (Load.capPos _))
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} {b : ℕ} {g : H → Status} {r : H → Choice}
def mark4 : Marks H := fun a j => decide (four a j)
theorem safe4 : safe (mark4 (H:=H)) := by
  intro a j
  refine ⟨(allPaid (a j)).1,?_⟩
  intro h p
  exact decide_eq_true ⟨h,fun k _ => by simp [edge,p]⟩

def Limit4 (b : ℕ) (g : H → Status) := Restrict b g ∧ ∀ j, badge (g j) ≠ 2

theorem uniqueTag4 (h : ∀ j k, four r j → four r k → j=k)
    (j k : H) (v : premium (r j).radius (mark4 r j) ≠ 1)
    (t : premium (r j).radius (mark4 r j)=premium (r k).radius (mark4 r k)) : j=k := by
  have p : mark4 r j=true := by by_contra z;simp [premium,z] at v
  have q : mark4 r k=true := by by_contra z;apply v;rw [t];simp [premium,z]

  exact h _ _ (of_decide_eq_true p) (of_decide_eq_true q)
theorem persist4 (h : Restrict b g) (u : ∀ j k, four r j → four r k → j=k)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    Restrict (b+1) (afterwards b g mark4 r) := by
  refine ⟨fun j => legalAfter (h.1 j) _ _,?_⟩
  intro j k e q m n
  simp only [afterwards,newAge (h.1 _) (l _)] at e q
  simp only [afterwards,Status.after] at m n
  have v (i) (x : (r i).shape=.dark) : 0 < ageAt b (g i) := by
    have v := (legalAge (h.1 i)).1
    have := l i x
    exact Nat.pos_of_ne_zero (fun d => Bool.false_ne_true (this.symm.trans (v.mp d)))
  by_cases a : (r j).shape=.dark <;> by_cases c : (r k).shape=.dark <;>
    by_cases d : ((r j).shape.atSlot 3).live=true <;> by_cases t : ((r k).shape.atSlot 3).live=true <;>
    simp only [a,c,d,t,if_true,if_false,Bool.false_eq_true] at e q m n <;> first
    | exact uniqueTag4 u j k m n
    | exact h.2 j k (by omega) (by omega) m n
    | exact (m rfl).elim
    | have := v j (by assumption);omega
    | have := v k (by assumption);omega
    | omega


theorem keep4 (h : Limit4 b g) (u : ∀ j k, four r j → four r k → j=k)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    Limit4 (b+1) (afterwards b g mark4 r) := by
  refine ⟨persist4 h.1 u l,fun j => ?_⟩
  unfold afterwards Status.after
  split_ifs
  · exact h.2 j
  · decide
  by_cases e : four r j
  · simp [badge,premium,mark4,e,e.1]
  simp [badge,premium,mark4,e]
variable [Fintype H] [DecidableEq H]
theorem reachable4 (u b : ℕ) (x : Bits 4) (i j : Bool) (g : H → Status)
    (h : Limit4 b g) {F G : Local H}
    (p : ∀ i j k, Limit4 (b+1) k → F i j k ≤ G i j k) :
    linear u b x mark4 F i j g ≤ linear u b x mark4 G i j g := by
  unfold linear advanceFee jointSum quoteWord
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  have o := keep4 h (onlyFour y) (fun t => noIdle (y:=picked y t) (s:=g t)
    (u:=u) (f:=stencil b x) (l:=role l t) (List.get_mem ..))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p _ _ _ o) (nonnegAvg _)) (prod_nonneg fun _ _ => costPos ..)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
