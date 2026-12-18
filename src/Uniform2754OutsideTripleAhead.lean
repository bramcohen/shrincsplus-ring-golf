import Uniform2754OutsideTriplePrefixSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
open Finset Contacts Batch Function Tensor Paths Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {n : ℕ} {k : Fin 3} {j t s : ℕ} {r : Ticket} {x y : Ticket}

/-- Ticket-specific observed data. Includes all ranks and the guard column.
The direction field in the unobserved gap is filled with false. -/
def view (k : Fin 3) (t : ℕ) (short : Bool) (x : Ticket) :=
  let endp := if short then t-12+22 else t+21
  ((draw k x).1.1,(draw k x).2,
    (fun i : Fin 44 => if i.val < t-12 ∨ endp ≤ i.val then (draw k x).1.2 i else false),
    (Event.path k x).site endp)

def history (k : Fin 3) (t : ℕ) (F : Finset (Fin n)) (a : Bucket n) :=
  fun i => view k t (decide (i ∈ F)) (a i)

theorem delayed (e : same k (t-12) x y) : view k t true x = view k t true y := by
  refine Prod.ext e.1.1 (Prod.ext e.1.2.1 (Prod.ext ?_ e.2))
  funext i
  simp only [view,if_true]
  split
  · exact e.1.2.2 i (by omega)
  rfl

theorem ordinary (e : retained k t x = retained k t y) :
    view k t false x = view k t false y := by
  have d := congrArg (fun z => z.2.2.1) e
  have u := congrArg Prod.fst e
  have v := congrArg (fun z => z.2.1) e
  have w := congrArg (fun z => z.2.2.2) e
  refine Prod.ext u (Prod.ext v (Prod.ext ?_ w))
  funext i
  simp only [view,Bool.false_eq_true,if_false]
  split
  · rename_i h
    have f := congrFun d i
    try dsimp only [retained] at f
    rw [if_pos (show i.val < t-10 ∨ t+21 ≤ i.val by omega),if_pos (show i.val < t-10 ∨ t+21 ≤ i.val by omega)] at f
    exact f
  rfl

theorem updateHistory (F : Finset (Fin n)) (i : Fin n) (a : Bucket n)
    (h : view k t (decide (i ∈ F)) x = view k t (decide (i ∈ F)) y) :
    history k t F (update a i x) = history k t F (update a i y) := by
  funext b
  by_cases b=i
  · subst b; simpa only [history,update_self] using h
  simp only [history,update_of_ne ‹b ≠ i›]

theorem plain (v : Names n) (i : Fin n) (hi : i ∉ Prefix.named v) (a : Bucket n)
    (e : retained k t x = retained k t y) (ht : t ≤ 23) :
    booked k j r v (update a i x) = booked k j r v (update a i y) := by
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext b
    by_cases eq : b=i
    · subst b; simp only [comp_apply,update_self,sameTag e ht]
    simp only [comp_apply,update_of_ne eq]
  unfold booked
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr (forall_congr' (fun b => ?_)) Iff.rfl
  by_cases eq : b=i
  · subst b
    have ne (l) : i ≠ v.2 l := by rintro rfl; exact hi (mem_image_of_mem _ (mem_univ _))
    simp [assigned,ne]
  simp only [update_of_ne eq]

private theorem invariant44 {m : ℕ} (hj : j ≤ 27) (hm : m ≤ 44) (v : Names n) (a : Bucket n)
    (i : Fin n) (ok : i ∈ Prefix.named v → m ≤ j+1) (x y : Ticket) (h : Prefix.fixed k m x y) :
    booked k j r v (update a i x) = booked k j r v (update a i y) := by
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext b
    by_cases eq : b=i
    · subst b
      simp only [comp_apply,update_self]
      exact Prod.ext (Prefix.later h 44 (by omega) le_rfl) (congrArg (fun z => z.2.1) h.2.1)
    simp only [comp_apply,update_of_ne eq]
  unfold booked
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr (forall_congr' (fun b => ?_)) Iff.rfl
  by_cases eq : b=i
  · subst b
    simp only [update_self]
    by_cases p : i ∈ Prefix.named v
    · have lim := ok p
      have u (z : ℕ) (hz : z ≤ 1) :
          (solo k x).pos () (j+1+z) = (solo k y).pos () (j+1+z) :=
        Prefix.later h (j+1+z) (by omega) (by omega)
      simp only [assigned,FrameOf.marker,u 1 le_rfl,
        u (far v.1) (by unfold far; split <;> omega),
        u (Triple.near v.1) (by unfold Triple.near; split <;> omega)]
    have ne (l) : i ≠ v.2 l := by rintro rfl;exact p (mem_image_of_mem _ (mem_univ _))
    simp [assigned,ne]
  simp only [update_of_ne eq]

theorem held (v : Names n) (i : Fin n) (a : Bucket n)
    (e : same k (t-12) x y) (hj : j ≤ 27) (gap : t-12+22 ≤ j+1) :
    booked k j r v (update a i x) = booked k j r v (update a i y) :=
  invariant44 hj (m:=t-12+22) (by omega) v a i (fun _ => gap) x y
    ⟨e.1.1,e.1.2.1,fun b h => e.1.2.2 b (Or.inr h),e.2⟩

#print axioms held
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
