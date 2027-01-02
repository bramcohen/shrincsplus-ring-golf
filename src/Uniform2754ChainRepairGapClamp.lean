import Uniform2754ChainRepairGapMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
open Cut
namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
def unfoldTo (u b : ℕ) (x : Coin) (Y : Bill H) : ℕ → Local H
  | 0 => fun i _ => Y i
  | n+1 => linear u (b-(n+1)) (word x (b-(n+1))) mark4 (unfoldTo u b x Y n)


theorem unfoldPos {Y : Bill H} (u b : ℕ) (x : Coin) (h : ∀ i g, 0 ≤ Y i g)
    (n : ℕ) : ∀ i j g, 0 ≤ unfoldTo u b x Y n i j g := by
  induction n with
  | zero => exact fun i _ => h i
  | succ n ih => exact fun i j g => positive _ _ _ _ i j g ih


section
variable {H : Type} [Fintype H] [DecidableEq H] (u b : ℕ) (U : Coin → Bill H)

def reserve (n : ℕ) : Local H :=
  average (fun x : Coin => unfoldTo u b x (U x) n)

def Fresh :=
  ∀ i : Fin 11, i.val<b → ∀ x : Coin, ∀ f : Bits 4,
    U (Function.update x.1 i f,x.2) = U x

theorem forget (h : Fresh b U) (x : Coin) (i : Fin 11) (f : Bits 4) (n : ℕ) (l : i.val+n<b)
    (hb : b≤11) :
    unfoldTo u b (Function.update x.1 i f,x.2) (U (Function.update x.1 i f,x.2)) n =
      unfoldTo u b x (U x) n := by
  induction n with
  | zero => rw [h i (by omega) x f];rfl
  | succ n ih =>
    have v : b-(n+1)<11 := by omega
    have e : (⟨b-(n+1),v⟩:Fin 11)≠i := by
      intro j;have := congrArg Fin.val j;simp at this;omega
    rw [unfoldTo,unfoldTo,ih (by omega)]
    simp only [word,dif_pos v,Function.update_of_ne e]

theorem stepMean (h : Fresh b U) (hb : b≤11)
    (n : ℕ) (hn : n<b) (i j : Bool) (g : H → Status) :
    reserve u b U (n+1) i j g = avg (fun f =>
      linear u (b-(n+1)) f mark4 (reserve u b U n) i j g) := by
  let a : Fin 11 := ⟨b-(n+1),by omega⟩
  rw [reserve,average,swapMean a]
  apply congrArg avg
  funext d
  rw [reserve,←linearMean]
  apply congrArg avg
  funext x
  rw [unfoldTo,forget u b U h x a d n (by unfold a;simp;omega) hb]
  change linear u a.val (word (Function.update x.1 a d,x.2) a.val) mark4 _ i j g = _
  simp only [word,dif_pos a.isLt,Fin.eta,Function.update_self]
  rfl

structure Table (Q : Quotes H) : Prop where
  fresh : Fresh b U
  exit : ∀ i j g, Limit4 b g → avg (fun x => U x i g) ≤ Q b i j g
  step : ∀ c, c<b → ∀ i j g, Limit4 c g →
      avg (fun f => linear u c f mark4 (Q (c+1)) i j g) ≤ Q c i j g

theorem replayTo (Q : Quotes H) (t : Table u b U Q) (hb : b≤11) (n : ℕ) (hn : n≤b)
    (i j : Bool) (g : H → Status) (h : Limit4 (b-n) g) :
    reserve u b U n i j g ≤ Q (b-n) i j g := by
  induction n generalizing i j g with
  | zero => exact t.exit _ _ _ h
  | succ n ih =>
    rw [stepMean u b U t.fresh hb n (by omega)]
    apply le_trans _ (t.step _ (by omega) i j g h)
    apply avgMono
    intro f
    apply reachable4 _ _ _ _ _ _ h
    rw [show b-(n+1)+1=b-n by omega]
    exact ih (by omega)

end
section
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ} {k : Fin 3}
  {z : Core k} {F : Fee H} {Y : Bill H}
def owner (u b : ℕ) (x : Coin) (Y : Bill H) : Quotes H :=
  fun c => unfoldTo u b x Y (b-c)


theorem initial (K : Finset H) : Limit4 0 (rootGroup K) := by
  refine ⟨Cut.initial K,fun j => ?_⟩
  unfold rootGroup
  split <;> decide
theorem move (u : ℕ) (x : Coin) (Z : Bill H)
    (h : ∀ i g, Limit4 b g → Y i g ≤ Z i g)
    (n : ℕ) (hn : n≤b) (i j : Bool) (g : H → Status) (h0 : Limit4 (b-n) g) :
    unfoldTo u b x Y n i j g ≤ unfoldTo u b x Z n i j g := by
  induction n generalizing i j g with
  | zero => exact h _ _ h0
  | succ n ih =>
    rw [unfoldTo,unfoldTo]
    apply reachable4 _ _ _ _ _ _ h0
    rw [show b-(n+1)+1=b-n by omega]
    exact ih (by omega)


end
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
   {U : Coin → Bill H} {Q : Quotes H}

theorem combineRoot (t : Table u b U Q) (hb : b≤11) :
    avg (fun x => normalized u false (owner u b x (U x))) ≤ normalized u false Q := by
  simp only [normalized,numerator,avgDivide,avgSeries,avgTimes]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  have q := replayTo u b U Q t hb b le_rfl false false (rootGroup K)
  rw [Nat.sub_self] at q
  exact mul_le_mul_of_nonneg_left (q (initial K)) (by positivity)


variable {k : Fin 3} {z : Core k} {F : Fee H} {Y : Bill H}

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
    exact carryStep hu hw hc m (needMask i m) mark4 safe4 (priceToPos _ b o.low n _)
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
    (Z : Bill H) (h : ∀ i g, Limit4 b g → Y i g ≤ Z i g) :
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
  exact move _ _ _ h b le_rfl _ _ _ (by rw [Nat.sub_self];exact initial K)

theorem assembleBoxes (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
    (P : Occurrence) (hp : ∀ a x, P k n a x → deepAt i k n a x)
    {T : Core k → Tail (Fin n)} {F : Core k → Fee (Fin n)}
    {Y : Core k → Bill (Fin n)} {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (h : Point k n b P T)
    (s : ∀ z, Residual b (T z) (F z))
    (o : ∀ z, PackageOffer k z b (F z) (Y z))
    (projection : ∀ z : Core k, ∀ d j g,
      Limit4 b g → Y z j g ≤ U (takeChanges (z.2,d)) j g)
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
      Limit4 b g → Y z j g ≤ U (takeChanges (z.2,d)) j g)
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


end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {H : Type} [Fintype H] [DecidableEq H]
def clamp (c : ℕ) (r s : Ranks H) : Ranks H :=
  (fun i => if i.val<c then r.1 i else s.1 i,
   fun i => if i.val<c then r.2 i else s.2 i)

theorem clampZero (r s : Ranks H) : clamp 0 r s=s := by simp [clamp]

theorem clampPut (i : Fin 11) (z : Row H i) (r s : Ranks H) :
    clamp i.val r (put i z s) = clamp (i.val+1) (put i z r) s := by
  apply Prod.ext <;> funext j <;> by_cases e : j=i
  all_goals first
    | subst j; simp [clamp,put]
    | have d : j.val≠i.val := fun p => e (Fin.ext p)
      simp only [clamp,put,Function.update_of_ne e];split_ifs <;> first | rfl | omega

theorem clampFixed (i : Fin 11) (z : Row H i) (r s : Ranks H) :
    put i z (clamp i.val r (put i z s)) = clamp i.val r (put i z s) := by
  apply Prod.ext <;> funext j <;> by_cases e : j=i
  all_goals first | subst j;simp [clamp,put] | simp [put,Function.update_of_ne e]

variable {T : Tail H} (w : Path) (b : ℕ) (a : H → Path)
    (hb : b ≤ 11) (h : ∀ e a r,0 ≤ T e a r)
include h in
theorem positiveAt (e : Bool) (r : Ranks H) (c : ℕ) : 0 ≤ localFee w a b c T e r := by
  unfold localFee;split;exact h ..;exact le_rfl

include hb h in
theorem fixedWord (i : Fin 11) (hi : i.val<b) (incoming : Bool) (z : Row H i)
    (r : Ranks H) (fixed : put i z r=r) :
    localFee w a b i.val T incoming r  ≤ 
      ∑ d : Mask, if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          localFee w a b (i.val+1) T (pending d) r else 0 := by
  let G (d : Mask) := if Duties w (4*i.val) (needMask incoming d) a then
        Masks.ind (digitMask a w i.val d z.1 z.2) *
          localFee w a b (i.val+1) T (pending d) r else 0
  have k (d) : 0 ≤ G d := by
    unfold G Masks.ind;split_ifs <;> (try simp only [one_mul,zero_mul]) <;>
      first | exact positiveAt w b a h _ _ _ | exact le_rfl
  rw [localFee]
  split
  · rename_i h0
    obtain ⟨d,u,v,n,t⟩ := splitWord w a hb i hi z r incoming (by rwa [fixed])
    rw [fixed] at t
    refine le_trans ?_ (single_le_sum (f:=G) (fun j _ => k j) (mem_univ d))
    unfold G;rw [if_pos u,Masks.ind,if_pos v,one_mul,localFee,if_pos n,t,if_neg (ne_of_lt hi)]
  exact sum_nonneg (fun d _ => k d)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
