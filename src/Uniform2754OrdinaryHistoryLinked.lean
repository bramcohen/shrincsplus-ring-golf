import Uniform2754OrdinaryHistoryPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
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
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
