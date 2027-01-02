import Uniform2754ChainRepairGapStep
import Uniform2754ChainRepairGapClamp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}

def ask (w : Path) (b : ℕ) (m d : Mask)
    (f : (H → Fin (radix b)) → Fin (radix b) → (H → Path) → ℚ)
    (a : H → Path) (z : H → Fin (radix b)) :=
  if Duties w (4*b) m a then avg (fun t => Masks.ind (digitMask a w b d z t) * f z t a) else 0

theorem indexedStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (hb : b<11)
    (d m : Mask) (mark : Marks H) (ok : safe mark)
    {f : (H → Fin (radix b)) → Fin (radix b) → (H → Path) → ℚ} {F : (H → Status) → ℚ}
    (lo : ∀ z t a, 0≤f z t a) (hi : ∀ a, 0≤F a)
    (next : ∀ z t, Carries p key w (b+1) (f z t) F) :
    Carries p key w b (fun a => avg (ask w b m d f a))
      (fun g => jointSum g u b (flipWord w (4*b)) m mark (quoteWord b d F g mark) /
        (radix b:ℚ)^Fintype.card H) := by
  intro S A M g old
  have hp (j) (x) (hx : x∈S j) := (old j).width x ((old j).carry.1 hx)
  have h (j) := (old j).carry.exact
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (h j))
  refine exactDuty hu hw hp hb h mark nz ok
    (fun x z => ask w b m d f (p ∘ x) z) ?_ ?_ (quoteWord b d F g mark) ?_ ?_
  · intro x z
    rw [ask];split
    · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (by unfold Masks.ind;split <;> norm_num) (lo z i _)) (by positivity)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _)
  intro r T N sub ne model _ rate z

  have v (t) := next z t T (fun j => extend p w (A j) b (r j)) N (afterwards b g mark r)
    (fun j => by rw [rate j];exact (old j).progress hu hw hb (sub j) (ne j) (model j) _ (ok r j))

  let L (x : H → X) (t : Fin (radix b)) := Masks.ind (matchesMask b d r z t) * f z t (p ∘ x)
  refine le_trans (b:=∑ x∈Fintype.piFinset T,avg (L x)) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
    rw [ask];split
    · simp only [allDigits (p ∘ x) w b l,L];exact le_rfl
    exact div_nonneg (sum_nonneg fun t _ => mul_nonneg (by unfold Masks.ind;split <;> norm_num)
      (lo z t _)) (by positivity)
  have sw : (∑ x∈Fintype.piFinset T,avg (L x)) = avg (fun t => ∑ x∈Fintype.piFinset T,L x t) := by
    unfold avg; rw [←sum_div,sum_comm]
  rw [quoteWord,mul_left_comm,←avgRight,sw]
  refine avgMono fun t => ?_
  unfold L
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (v t) (by unfold Masks.ind;split <;> norm_num)
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {H : Type} [Fintype H] [DecidableEq H]
def entered (w : Path) (b : ℕ) (T : Tail H) (c : ℕ) (r : Ranks H) (e : Bool) (a : H → Path) :=
  avg (fun s => localFee w a b c T e (clamp c r s))

theorem enteredStep {T : Tail H} (w : Path) (b : ℕ) (hb : b ≤ 11) (h : ∀ e a r,0 ≤ T e a r)
    (i : Fin 11) (hi : i.val<b) (e : Bool) (r : Ranks H) (a : H → Path) :
    entered w b T i.val r e a  ≤ 
      ∑ d : Mask, avg (ask w i.val (needMask e d) d
        (fun z t => entered w b T (i.val+1) (put i (z,t) r) (pending d)) a) := by
  rw [entered,expand i]
  refine le_trans (avgMono fun z => avgMono fun s =>
    fixedWord w b a hb h i hi e z _ (clampFixed i z r s)) ?_
  simp_rw [avgSeries,clampPut]
  refine sum_le_sum fun d _ => ?_
  rw [avgProd]
  refine avgMono fun z => ?_
  rw [ask]
  split
  · rename_i g
    simp only [if_pos g,avgTimes,entered]
    exact le_rfl
  rename_i g
  simp only [if_neg g,avg,sum_const_zero,zero_div]
  exact le_rfl

theorem enteredPos {T : Tail H} (w : Path) (b : ℕ) (h : ∀ e a r,0 ≤ T e a r)
    (c : ℕ) (r : Ranks H) (e : Bool) (a : H → Path) : 0 ≤ entered w b T c r e a :=
  div_nonneg (sum_nonneg fun _ _ => positiveAt w b a h ..) (by positivity)
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
    {k : Fin 3} {z : Core k} {T : Tail H} {Y : Bill H}
structure Ranked (k : Fin 3) (z : Core k) (b : ℕ) (T : Tail H) (Y : Bill H) : Prop where
  low : ∀ e a r,0 ≤ T e a r
  high : ∀ i g,0 ≤ Y i g
  transfer : ∀ r i, Carries (routeOf k) Prod.fst (routeOf k z) b
    (entered (routeOf k z) b T b r i) (Y i)

theorem pinned (hb : b ≤ 11) (o : Ranked k z b T Y) (d : Bool)
    (n : ℕ) (hn : n ≤ b) (i j : Bool) (r : Ranks H) :
    Carries (routeOf k) Prod.fst (routeOf k z) (b-n)
      (entered (routeOf k z) b T (b-n) r i)
      (unfoldTo (Event.width k) b (takeChanges (z.2,d)) Y n i j) := by
  have hu := widthOK k
  have hw : ((routeOf k z).site 0).val < Event.width k := z.1.isLt
  induction n generalizing i j r with
  | zero => rw [Nat.sub_zero];exact o.transfer _ _
  | succ n ih =>
    let c : Fin 11 := ⟨b-(n+1),by omega⟩
    have hc : c.val<11 := c.isLt
    have t : c.val+1=b-n := by unfold c;simp;omega
    intro S A M g old
    have e : stencil c.val (word (takeChanges (z.2,d)) c.val) = flipWord (routeOf k z) (4*c.val) := by
      rw [word,dif_pos hc];exact corrected k z d c
    refine le_trans (sum_le_sum fun x _ => enteredStep _ b hb o.low c (by omega) i r (routeOf k ∘ x)) ?_
    rw [unfoldTo,linear,advanceFee,sum_comm,mul_sum]
    unfold c at e; rw [e]
    apply sum_le_sum
    intro m _
    refine indexedStep hu hw hc m (needMask i m) mark4 safe4
      (fun z t => enteredPos _ _ o.low _ _ _) (unfoldPos _ b _ o.high n _ _) ?_ S A M g old
    intro f y
    rw [t]
    exact ih (by omega) (pending m) (paid j m) (put c (f,y) r)
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
open Cut
namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
    {k : Fin 3} {z : Core k} {T : Tail H} {Y : Bill H}
theorem rankSum (hb : b≤11) (o : Ranked k z b T Y) (d : Bool) :
    (∑ a : H → Core k, avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 T false)) ≤
      (2:ℚ)^(44*Fintype.card H) *
        numerator (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Y) := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet (routeOf k) (routeOf k z) K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (routeOf k (a j)).site 0=(routeOf k z).site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 T false))
    (fun a => div_nonneg (sum_nonneg fun _ _ => positiveAt _ _ _ o.low ..) (by positivity))).trans ?_
  rw [numerator,mul_sum]
  apply sum_le_sum
  intro K _
  let r : Ranks H := (fun i _ => ⟨0,(Paths.limits i.val).1⟩,fun i => ⟨0,(Paths.limits i.val).1⟩)
  have t := pinned hb o d b le_rfl false false r
  rw [Nat.sub_self] at t
  have e := t _ _ _ _ (root z K)
  rw [exactRoot,mul_assoc] at e
  simp only [entered,clampZero] at e;exact e


theorem rankCost (hb : b≤11) (o : Ranked k z b T Y) (d : Bool)
    (Z : Bill H) (h : ∀ i g, Limit4 b g → Y i g ≤ Z i g) :
    avg (fun a : H → Core k => avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 T false)) ≤
      normalized (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Z) := by
  rw [avg,Fintype.card_fun,coreSize k,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_pow,←pow_mul]
  apply le_trans (div_le_div_of_nonneg_right (rankSum hb o d) (by positivity))
  rw [mul_comm ((Event.width k:ℚ)^_),mul_div_mul_left _ _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact move _ _ _ h b le_rfl _ _ _ (by rw [Nat.sub_self];exact initial K)

theorem assembleRanks (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
    (P : Occurrence)
    {T : Core k → Tail (Fin n)}
    {Y : Core k → Bill (Fin n)} {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (h : avg (fun z => avg (fun a => avg (observedAt k n P z a))) ≤
      avg (fun z => avg (fun a : Fin n → Core k =>
        avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 (T z) false))))
    (o : ∀ z, Ranked k z b (T z) (Y z))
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
    exact h.trans (avgMono fun z => rankCost hb (o z) d _ (projection z d))
  have y := avgMono v
  rw [avgConst,avgTimes,globalCoins] at y
  exact y.trans (mul_le_mul_of_nonneg_left (combineRoot t hb) (Load.capPos _))



end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
