import Alias29ContactsPairCutRoot
import Alias29ContactsPairCutSweep
import Alias29ContactsPairCutSample
import Alias29ContactsPairCutRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500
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
      linear u (b-(n+1)) f defer (reserve u b U n) i j g) := by
  let a : Fin 11 := ⟨b-(n+1),by omega⟩
  rw [reserve,average,swapMean a]
  apply congrArg avg
  funext d
  rw [reserve,←linearMean]
  apply congrArg avg
  funext x
  rw [unfoldTo,forget u b U h x a d n (by unfold a;simp;omega) hb]
  change linear u a.val (word (Function.update x.1 a d,x.2) a.val) defer _ i j g = _
  simp only [word,dif_pos a.isLt,Fin.eta,Function.update_self]
  rfl

structure Table (Q : Quotes H) : Prop where
  fresh : Fresh b U
  exit : ∀ i j g, Restrict b g → avg (fun x => U x i g) ≤ Q b i j g
  step : ∀ c, c<b → ∀ i j g, Restrict c g →
      avg (fun f => linear u c f defer (Q (c+1)) i j g) ≤ Q c i j g

theorem replayTo (Q : Quotes H) (t : Table u b U Q) (hb : b≤11) (n : ℕ) (hn : n≤b)
    (i j : Bool) (g : H → Status) (h : Restrict (b-n) g) :
    reserve u b U n i j g ≤ Q (b-n) i j g := by
  induction n generalizing i j g with
  | zero => exact t.exit _ _ _ h
  | succ n ih =>
    rw [stepMean u b U t.fresh hb n (by omega)]
    apply le_trans _ (t.step _ (by omega) i j g h)
    apply avgMono
    intro f
    apply reachable _ _ _ _ _ _ h
    rw [show b-(n+1)+1=b-n by omega]
    exact ih (by omega)
#print axioms replayTo
end

section
variable (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
  (P : Occurrence) (hp : ∀ a x, P k n a x → deepAt i k n a x)

include e hp in
theorem implied (z : Core k) (a : Fin n → Core k) (r : Ranks (Fin n)) (v : Extras k n)
    (h : event k n P z a r v) :
    before (routeOf k z) (routeOf k ∘ a) b 0 false r := by
  let y := (reorder k n).symm (z,a,r,v)
  have t : before (target k y.2) (HPath k y.1) b 0 false (trials k y.1 y.2) := by
    have l := (hp y.1 y.2 h).2
    refine ⟨by simp,?_⟩
    intro j _ u
    have d : j<44 := by have := l.1;omega
    by_cases q : covered (target k y.2) (HPath k y.1) (trials k y.1 y.2) j
    · exact Or.inl q
    exact Or.inr (fromImmediate k y.1 y.2 d q
      ((l.2.2.2 j (by omega)).resolve_left (mt (trialEq k y.1 y.2 d).mpr q)))
  simpa only [target,HPath,trials,y,reorder,Equiv.coe_fn_symm_mk,Equiv.apply_symm_apply] using t

include hi e hp in
theorem ticketBound (T : Core k → Tail (Fin n)) (F : Core k → Fee (Fin n))
    (s : ∀ z, Residual b (T z) (F z)) (h : Point k n b P T) :
    occurrenceCost P k n ≤ Load.unitCap k * avg (fun z => avg (fun a : Fin n → Core k =>
       priceTo (routeOf k z) b (F z) b false (routeOf k ∘ a))) := by
  rw [rearrange]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro z
  apply avgMono
  intro a
  refine le_trans ?_ (ranks _ b _ (by omega) (s z) b le_rfl false)
  apply avgMono
  intro r
  rw [Nat.sub_self,localFee]
  split
  · have t := h z a r
    by_cases d : 0=b
    · rw [if_pos d]
      simpa [←d,request] using t
    rw [if_neg d];exact t
  rename_i j
  have u (v : Extras k n) : ¬event k n P z a r v := mt (implied k n b i e P hp z a r v) j
  simp [observedAt,Masks.ind,u,avg]
#print axioms ticketBound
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

theorem assemble (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
    (P : Occurrence) (hp : ∀ a x, P k n a x → deepAt i k n a x)
    {T : Core k → Tail (Fin n)} {F : Core k → Fee (Fin n)}
    {Y : Core k → Bill (Fin n)} {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (h : Point k n b P T)
    (s : ∀ z, Residual b (T z) (F z))
    (o : ∀ z, Offer k z b (F z) (Y z))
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
    exact rootCost hb (o z) d _ (projection z d)
  have y := avgMono v
  rw [avgConst,avgTimes,globalCoins] at y
  exact y.trans (mul_le_mul_of_nonneg_left (combineRoot t hb) (Load.capPos _))

#print axioms assemble
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
