import Uniform2754OrdinaryHistoryFirst
import Alias29ContactsPairSigns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
section
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {g : H → Status} {d : Fin 4}
variable {q z u : ℕ} {key : X → Fin u} {M N A : H → ℚ} {V Z : H → Finset X}
    {r : H → Choice} {b : H → Run} {T : ℕ → ℕ → ℚ} {x : Row H 8}

def both (a : H → Path) (w : Path) (q z : ℕ) (d : Fin 4) (x : Row H 8) :=
  possible a w d ∧ permits a w 32 q z (fun i => i ∈ loss a w 8 x)

theorem jointly [DecidableEq X] (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (mv : ∀ j,∀ y ∈ Z j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (d : Fin 4) (Y : Menu q z b x) :
    (∑ a ∈ Fintype.piFinset Z,Masks.ind (both (p ∘ a) w q z d x) * finalValue w (p ∘ a)) ≤
    ∑ i ∈ initial q z d r b, ∑ e ∈ Y.choices, (i.2 * e.2) *
      ∑ a ∈ Fintype.piFinset (pairBox p Z w (i.1,e.1)), finalValue w (p ∘ a) := by
  let B := fun i e : Plan H × ℚ => Fintype.piFinset (pairBox p Z w (i.1,e.1))
  let L := Fintype.piFinset Z
  let F := fun a : H → X => finalValue w (p ∘ a)
  have sub (i e) : B i e ⊆ L := fun a h =>
    Fintype.mem_piFinset.mpr fun j => (mem_filter.mp (Fintype.mem_piFinset.mp h j)).1
  have eq (i e) : (∑ a ∈ B i e,F a) =
      ∑ a ∈ L, if a ∈ B i e then F a else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i e)]
  change _ ≤ ∑ i ∈ initial q z d r b,∑ e ∈ Y.choices, (i.2 * e.2) * ∑ a ∈ B i e,F a
  simp_rw [eq,mul_sum]
  have swap (i : Plan H × ℚ) :
      (∑ e ∈ Y.choices,∑ a ∈ L, (i.2 * e.2) * (if a ∈ B i e then F a else 0)) =
      ∑ a ∈ L,∑ e ∈ Y.choices, (i.2 * e.2) * (if a ∈ B i e then F a else 0) := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  have low : 0 ≤ F a := finalNN ..
  have nn (i) (hi : i ∈ initial q z d r b) (e) (he : e ∈ Y.choices) :
      0 ≤ (i.2 * e.2) * (if a ∈ B i e then F a else 0) :=
    mul_nonneg (mul_nonneg (safe hi).1 (Y.low e he)) (by split <;> first | exact low | exact le_rfl)
  unfold Masks.ind
  split
  · rename_i h
    obtain ⟨o,hit,ph⟩ := firstCover hq v h.1
      (fun j => mv j _ (Fintype.mem_piFinset.mp ha j))
      (fun j => mz j _ (Fintype.mem_piFinset.mp ha j))
    obtain ⟨t,ok,ht⟩ := approve (a:=p ∘ a) (w:=w) (r:=b) x
      (fun j => mz j _ (Fintype.mem_piFinset.mp ha j)) h.2
    have all := one_le_mul_of_one_le_of_one_le ph (Y.cover t ok)
    refine (mul_le_mul_of_nonneg_right all low).trans ?_
    simp_rw [sum_mul,mul_sum,sum_mul]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro e he
    split
    · rename_i li
      split
      · rename_i le
        have mem : a ∈ B i e := Fintype.mem_piFinset.mpr fun j =>
          mem_filter.mpr ⟨Fintype.mem_piFinset.mp ha j,fun y hy => hit j y (li j y hy),
            fun y hy => (ht j y (le j y hy)).2⟩
        rw [if_pos mem]
      rw [mul_zero,zero_mul]
      exact nn i hi e he
    rw [zero_mul,zero_mul]
    exact nn i hi e he
  rw [zero_mul]
  exact sum_nonneg fun i hi => sum_nonneg (nn i hi)

def pairPrice (u : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (Y : Menu q z b x) :=
  max 0 (∑ i ∈ initial q z d r b,∑ e ∈ Y.choices, (i.2 * e.2) *
    pairCost (plainAfter g 8 b (fun _ => true)) u (i.1,e.1) T)

theorem pairBound [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (old : ∀ j, Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    (d : Fin 4) (Y : Menu q z b x) :
    (∑ a ∈ Fintype.piFinset Z,Masks.ind (both (p ∘ a) w q z d x) * finalValue w (p ∘ a)) ≤
      (∏ j,N j)*pairPrice u T d r (afterwards 7 g defer r) Y := by
  have nn (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine (jointly hq v (r:=r) (fun j y hy => mv j y (sz j hy)) mz d Y).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nn j)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (safe hi).1 (Y.low e he))
  rw [pairCost,←amountScale]
  refine mixedCost hu hw (key:=key) ?_ T cap
  intro j
  have st : pairBox p Z w (i.1,e.1) j ⊆ Z j := filter_subset _ _
  let v := plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j
  change Port p key w (pairBox p Z w (i.1,e.1) j) (pairStatus v (i.1 j) (e.1 j))
    (fun y => N j * pairWeight v u (i.1 j) (e.1 j) y)
  unfold v
  cases hf : i.1 j with
  | none =>
    exact enroll hu hw (mid j) (sz j) (nz j) st (r:=.plain (b j))
      (m:=true) (fun y hy => ⟨mz j y hy,trivial⟩) (next j) (e.1 j) (Y.dark e he j)
      (fun t ht _ hx => (mem_filter.mp hx).2.2 t ht)
  | some t =>
    obtain ⟨a,l⟩ := (safe hi).2 j t hf
    have one := mid j
    have two := next j
    have mm := mv j
    unfold plainAfter afterwards at one two ⊢
    rw [a] at one two mm ⊢
    exact double hu hw (old j) (sv j) (nv j) (sz j) (nz j) st
      (r:=.dark) (fun y hy => (mm y hy).1) (mz j) one two (some t) (e.1 j)
      (fun _ _ => ⟨rfl,l⟩) (Y.dark e he j)
      (fun t' ht _ hx => (mem_filter.mp hx).2.1 t' (hf.trans ht))
      (fun t' ht _ hx => (mem_filter.mp hx).2.2 t' ht)

#print axioms pairBound
end

section
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {w : Path}
    {q z u : ℕ} {key : X → Fin u} {T : ℕ → ℕ → ℚ}

theorem bothAvg (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (d : Fin 4) (a : H → Path) :
    avg (later 7 d w a) ≤ avg (fun x : Row H 8 =>
      Masks.ind (both a w q z d x) * finalValue w a) := by
  by_cases h : possible a w d
  · have eq (x : Row H 8) : both a w q z d x ↔
        permits a w 32 q z (fun i => i ∈ loss a w 8 x) := and_iff_right h
    simp_rw [eq,avgRight]
    exact twelve hq v (by decide : (7:Fin 11).val ≤ 7)
  have no (r c y) : ¬beyond 7 d w a r c y := fun e => h ⟨r,c,y,e⟩
  simp [both,h,Partial.later,Masks.ind,no,avg]

def linked (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z) (d : Fin 4) : Amount H :=
  fun g r =>
    let v := afterwards 7 g defer r
    totalFee u 8 v fun b => avg (fun x => pairPrice u T d r v (policy v b x))

theorem linkedNN (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z) (d : Fin 4)
    (g : H → Status) (r : H → Choice) : 0 ≤ linked u T policy d g r :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..)
    (div_nonneg (sum_nonneg fun _ _ => le_max_left ..) (Nat.cast_nonneg _))

theorem pairedBridge [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    {n : ℕ} (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    (policy : Policy (Fin n) q z) (d : Fin 4) :
    Bridge p key w 7 defer (suffixMean n 7 d w) (linked u T policy d) := by
  intro S M g hp old r V N sub ne model nx
  have hq' : Fintype.card (Fin n) ≤ q := by simpa using hq
  let f := fun a : Fin n → Path => avg (fun x : Row (Fin n) 8 =>
    Masks.ind (both a w q z d x) * finalValue w a)
  have low (a) : 0 ≤ f a :=
    div_nonneg (sum_nonneg fun x _ => mul_nonneg
      (by unfold Masks.ind;split <;> norm_num) (finalNN ..)) (Nat.cast_nonneg _)
  refine le_trans (b:=∑ a ∈ Fintype.piFinset V, f (p ∘ a))
    (sum_le_sum fun _ _ => bothAvg hq' v d _) ?_
  unfold linked
  dsimp only
  refine allRuns hu hw (by decide : 8<11) (fun j a ha => hp j a (sub j ha)) nx f _ low ?_ ?_
  · exact fun _ _ => div_nonneg (sum_nonneg fun _ _ => le_max_left ..) (Nat.cast_nonneg _)
  intro b _ Z B sz nz mz next
  simp only [f,←sumAvg8,←avgTimes]
  apply avgMono
  intro x
  exact pairBound hu hw hq' v old sub ne sz nz model mz nx next (by simpa using cap)
    d (policy _ b x)

theorem linkedPrice (k : Fin 3) (d : Fin 4) {n : ℕ} (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h) (policy : Policy (Fin n) q z) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      raw (Event.width k) 7 d (linked (Event.width k) T policy d) := by
  refine replay k n 7 d _ (linkedNN _ _ _ _) ?_
  intro a
  exact pairedBridge (widthOK k) a.1.isLt hq v cap policy d

def target (k : Fin 3) (n : ℕ) (d : Fin 4) : ℚ :=
  let u := Event.width k
  let policy := simple (Fin n) n (Ordinary2754.cap n)
  min (proposed k n d) (Load.unitCap k * raw u 7 d (linked u table8 policy d))

theorem combined (k : Fin 3) (d : Fin 4) {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 28) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ target k n d :=
  le_min (physical k d lo hi)
    (linkedPrice k d le_rfl (Ordinary2754.forecast n lo hi).limits
      (T:=table8) (fun _ _ _ => le_rfl) (simple (Fin n) n (Ordinary2754.cap n)))

#print axioms combined
end

open Contacts Cover PhysicalRanks Finset Paired Paths Batch _root_.Alias29.CDF
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H]

theorem productAvg {G : Type} [Fintype G] (f : H → G → ℚ) :
    avg (fun z : H → G => ∏ j, f j (z j)) = ∏ j, avg (f j) := by
  simp only [avg,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,card_univ]
  rw [Fintype.prod_sum]

def maskOf (b : Fin 11) (r : H → Choice) (x : Row H b) : Paired.Mask :=
  univ.filter fun i => ¬hitDigit b.val r x.1 x.2 i

def coeff (b : Fin 11) (r : H → Choice) (m : Paired.Mask) :=
  avg (fun a : Fin (radix b.val) =>
    ∑ y : Masks.Mask, orientation m y *
      ∏ j, avg (fun c => Masks.ind (offerAt b.val ((r j).run.atom 1) c ≤ testRank b.val a y)))

theorem coeffEq (b : Fin 11) (r : H → Choice) (m : Paired.Mask) :
    avg (fun x : Row H b => Masks.ind (maskOf b r x = m)) = coeff b r m := by
  have eq (x : Row H b) : maskOf b r x = m ↔ matchesMask b.val m r x.1 x.2 := by
    simp only [maskOf,Finset.ext_iff,mem_filter,mem_univ,true_and,matchesMask]
    exact forall_congr' fun _ => by tauto
  rw [avgProd,swapAvg,coeff]
  simp_rw [eq,signedMask,avgSeries,avgTimes,←productAvg]

theorem reduce (b : Fin 11) (r : H → Choice) (f : Paired.Mask → ℚ) :
    avg (fun x : Row H b => f (maskOf b r x)) = ∑ m, coeff b r m * f m := by
  simp_rw [←coeffEq,←avgRight,←avgSeries]
  apply congrArg avg
  funext x
  simp [Masks.ind]

def selectByMask (q z : ℕ) (r : H → Run) (m : Paired.Mask) : Finset (Plan H × ℚ) :=
  let fallback : Finset (Plan H × ℚ) := {(fun _ => none,1)}
  match firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | none => fallback
  | some d =>
    if 0 < invoice q z 32 d (used r) then
      offers (depth 32 d (used r)) (invoice q z 32 d (used r)) r d
    else fallback

theorem maskChoices (q z : ℕ) (r : H → Run) (x : Row H 8) :
    (fractional q z r x).choices =
      selectByMask q z r (maskOf 8 (fun j => .plain (r j)) x) := by
  have eq : (fun i => i ∈ maskOf 8 (fun j => .plain (r j)) x) = deficient r 8 x := by
    funext i
    simp [maskOf,deficient]
  unfold selectByMask
  rw [eq]
  unfold fractional
  dsimp only
  split
  · rename_i e
    simp [e,grant]
  · rename_i d e
    by_cases h : 0 < invoice q z 32 d (used r) <;> simp [e,h,slot,grant]

def byMask (u q z : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (b : H → Run) (m : Paired.Mask) :=
  max 0 (∑ i ∈ initial q z d r b,∑ e ∈ selectByMask q z b m, (i.2 * e.2) *
    pairCost (plainAfter g 8 b (fun _ => true)) u (i.1,e.1) T)

theorem ranked (u q z : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (b : H → Run) :
    avg (fun x => pairPrice u T d r g (fractional q z b x)) =
    ∑ m, coeff 8 (fun j => .plain (b j)) m * byMask u q z T d r g b m := by
  rw [←reduce]
  simp only [pairPrice,maskChoices,byMask]

theorem rawSize (n : ℕ) :
    (available 16 8 (fun _ : Fin n => Status.pending)).card = 19^n := by
  rw [available,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact congrArg (fun m : ℕ => m^n) (by decide +kernel :
    (Paired.menu Status.pending 16 8).toFinset.card = 19)

#print axioms rawSize
#print axioms ranked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
