import Uniform2754OrdinaryHistoryAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 18000

section
section
section
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

def maskedTail (q z : ℕ) (d : Fin 4) (w : Path) : Cut.Tail H :=
  fun i a r => if Wide.test a w 28 q z r then Partial.tail 7 d w i a r else 0

theorem eventTest (k : Fin 3) {n : ℕ} (d : Fin 4) (hq : n ≤ q) (v : Wave.valid q z)
    {b : Core k} {a : Fin n → Core k} {r : Ranks (Fin n)} {e : Cut.Extras k n}
    (h : Cut.event k n (deepAt (28+d.val)) b a r e) :
    Wide.test (routeOf k ∘ a) (routeOf k b) 28 q z r := by
  let y := (Cut.reorder k n).symm (b,a,r,e)
  have law : Cut.reorder k n y = (b,a,r,e) := Equiv.apply_symm_apply _ _
  let p := HPath k y.1
  let w := Paired.target k y.2
  let c := (drawAll k (Fin n) y.1).2.2.2
  let t := (draw k y.2).2.2.1
  have regular : deepAt (28+d.val) k n y.1 y.2 := h
  change ((draw k y.2).1,(drawAll k (Fin n) y.1).1,trials k y.1 y.2,
      (drawAll k (Fin n) y.1).2.2,(draw k y.2).2.2) = _ at law
  simp only [Prod.mk.injEq] at law
  rw [←law.1,←law.2.1,←law.2.2.1]
  change Wide.test p w 28 q z (trials k y.1 y.2)
  have all (i : Fin 4) :
      Joined (paths (fun j => completePath (p j) (c j))) (45-(28+i.val)) (28+i.val+1)
        (Sibling (completePath w t) (28+i.val)) ∨
        covered (completePath w t) (fun j => completePath (p j) (c j))
          (trials k y.1 y.2) (28+i.val) := by
    have u : (fun j => completePath (p j) (c j)) = Event.path k ∘ y.1 :=
      funext fun j => restore k (y.1 j)
    have u' : completePath w t = Event.path k y.2 := restore ..
    rw [u,u']
    rcases regular.1.1 _ (by omega : 28+i.val < 44) with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr h)
  obtain ⟨o,f,g⟩ := roster (by decide : 28+4 ≤ 36) (by simpa using hq :
    Fintype.card (Fin n) ≤ q) v all
  have eq : deficit (fun j => completePath (p j) (c j)) (completePath w t)
      (trials k y.1 y.2) 28 = deficit p w (trials k y.1 y.2) 28 :=
    funext fun i => propext (not_congr (original _ (by omega : 28+i.val<44)))
  rw [eq,busyEq p w c t (by decide : 28+4 ≤ 36)] at f
  exact ⟨o,f,fun j u h => ⟨originalDark _ _ _ _ (by decide : 28+4 ≤ 36) (g j u h).1,
    (u.original _ _ _ _ (by decide : 28+4 ≤ 36)).mp (g j u h).2⟩⟩

theorem maskedPoint (k : Fin 3) {n : ℕ} (d : Fin 4) (hq : n ≤ q) (v : Wave.valid q z) :
    Cut.Point k n 7 (deepAt (28+d.val)) (fun b => maskedTail q z d (routeOf k b)) := by
  intro b a r
  dsimp only [maskedTail,Cut.observedAt]
  split
  · exact Partial.point k 7 d b a r
  rename_i h
  have no (e : Cut.Extras k n) : ¬Cut.event k n (deepAt (28+d.val)) b a r e :=
    fun s => h (eventTest k d hq v s)
  simp [Masks.ind,no,avg]
end

variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

def verifiedSuffix (q z : ℕ) (d : Fin 4) (w : Path) (m : Paired.Mask) (a : H → Path) :=
  if permits a w 28 q z (fun i => i ∈ m) then avg (later 7 d w a) else 0

theorem verifiedNN (q z : ℕ) (d : Fin 4) (w : Path) (m : Paired.Mask) (a : H → Path) :
    0 ≤ verifiedSuffix q z d w m a := by
  unfold verifiedSuffix
  split
  · exact div_nonneg (sum_nonneg fun _ _ => laterPos ..) (Nat.cast_nonneg _)
  exact le_rfl

def maskedFee (q z : ℕ) (d : Fin 4) (w : Path) : Cut.Fee H :=
  fun i a => ∑ m ∈ Partial.missing d,avg (realWord w 7 (Partial.due i d m)
    m (verifiedSuffix q z d w m) a)

theorem maskedBound (q z : ℕ) (d : Fin 4) (w : Path) (i : Bool) (a : H → Path) :
    avg (maskedTail q z d w i a) ≤ maskedFee q z d w i a := by
  let V (m : Paired.Mask) (r : Ranks H) :=
    if permits a w 28 q z (fun j => j ∈ m) then later 7 d w a r else 0
  have nn (m r) : 0 ≤ V m r := by unfold V;split;exact laterPos ..;exact le_rfl
  let f (y : Row H 7) (r : Ranks H) (m : Paired.Mask) :=
    if Duties w 28 (Partial.due i d m) a then
      Masks.ind (digitMask a w 7 m y.1 y.2) * V m r else 0
  have lo (y r m) : 0 ≤ f y r m := by
    unfold f Masks.ind;split_ifs <;> simp [nn]
  have sel (y r) : maskedTail q z d w i a (put 7 y r) ≤ ∑ m ∈ Partial.missing d, f y r m := by
    unfold maskedTail
    split
    · rename_i testOK
      unfold Partial.tail
      split
      · rename_i need
        obtain ⟨m,hm,h,g⟩ := Partial.choose 7 d i w a y r need
        have eq : deficit a w (put 7 y r) 28 = fun j => j ∈ m := by
          have v := (stripMask a w m 7 (put 7 y r).1 (put 7 y r).2).mpr
            (by simpa only [put,Function.update_self] using g)
          exact funext fun j => propext ((not_congr (v j)).trans not_not)
        unfold Wide.test at testOK
        rw [eq] at testOK
        refine le_trans ?_ (single_le_sum (f:=f y r) (fun j _ => lo y r j)
          (mem_filter.mpr ⟨mem_univ _,hm⟩))
        change Duties w 28 (Partial.due i d m) a at h
        change digitMask a w 7 m y.1 y.2 at g
        unfold f V
        rw [if_pos h,Masks.ind,if_pos g,one_mul,if_pos testOK,laterSame 7 d w a r 7 le_rfl y]
      exact sum_nonneg (fun j _ => lo y r j)
    exact sum_nonneg (fun j _ => lo y r j)
  rw [Paired.expand 7]
  refine le_trans (avgMono fun y => avgMono (sel y)) ?_
  simp_rw [avgOn]
  unfold maskedFee
  apply sum_le_sum
  intro m _
  rw [avgProd]
  apply avgMono
  intro y
  have e : avg (V m) = verifiedSuffix q z d w m a := by
    unfold V verifiedSuffix
    by_cases he : permits a w 28 q z (fun j => j ∈ m) <;> simp [he,avg]
  unfold f
  rw [realWord]
  split
  · simp_rw [avgTimes,avgRight,e]
    exact le_rfl
  simp [avg]

theorem maskedResidual (q z : ℕ) (d : Fin 4) (w : Path) :
    Cut.Residual 7 (maskedTail (H:=H) q z d w) (maskedFee q z d w) where
  positive i a r := by
    unfold maskedTail
    split
    · exact (Partial.residual 7 d w).positive i a r
    exact le_rfl
  unchanged j h i a y r := by
    have e : deficit a w (put j y r) 28 = deficit a w r 28 :=
      funext fun t => propext (not_congr (unchanged _ _ j y r _ (by omega) (by omega)))
    simp only [maskedTail,Wide.test,e,(Partial.residual 7 d w).unchanged j h i a y r]
    rfl
  bound i a := maskedBound q z d w i a
end

variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}


variable {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u}
theorem maskStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (b : Fin 11)
    (m t : Paired.Mask) (mark : Marks H) (ok : Paired.safe mark)
    {F : (H → Path) → ℚ} {V : Amount H}
    (lo : ∀ a, 0≤F a) (hi : ∀ g r, 0≤V g r)
    (next : Bridge p key w b mark F V) :
    Advances p key w b.val (fun a => avg (realWord w b.val t m F a))
      (fun g => jointSum g u b.val (flipWord w (4*b.val)) t mark (afterCost b m V g) /
        (radix b.val:ℚ)^Fintype.card H) := by
  intro S M g hp old
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
  refine dutyJoint hu hw hp b.isLt old mark nz ok
    (fun x z => realWord w b.val t m F (p ∘ x) z) ?_ ?_
    (afterCost b m V g) ?_ ?_
  · intro x z
    rw [realWord];split
    · exact mul_nonneg (nonnegAvg _) (lo _)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _ _)
  intro r T N sub ne model h z
  have v := next S M g hp old r T N sub ne model h
  rw [afterCost,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (nonnegAvg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
  rw [realWord];split
  · simp only [allDigits (p ∘ x) w b.val l]
    exact le_rfl
  exact mul_nonneg (nonnegAvg _) (lo _)
end

variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

abbrev Strategy (H : Type) := Paired.Mask → Amount H
def maskedExit (u : ℕ) (d : Fin 4) (V : Strategy H) (x : Bits 4) : Cut.Bill H :=
  fun i g => max 0 (∑ m ∈ Partial.missing d,
    jointSum g u 7 (stencil (7:Fin 11).val x) (Partial.due i d m) defer
      (afterCost 7 m (V m) g) / (radix 7:ℚ)^Fintype.card H)

def maskedRaw (u : ℕ) (d : Fin 4) (V : Strategy H) :=
  Paired.normalized u false (earlyRows u 7 (maskedExit u d V))

variable (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n))
theorem maskedOffer (b : Core k) (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ m,Bridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (verifiedSuffix q z d (routeOf k b) m) (V m)) :
    Cut.Offer k b 7 (maskedFee q z d (routeOf k b))
      (maskedExit (Event.width k) d V ((takeChanges (b.2,false)).1 7)) where
  low := by
    intro i a
    unfold maskedFee
    apply sum_nonneg
    intro m _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro y _
    rw [realWord]
    split
    · exact mul_nonneg (nonnegAvg _) (verifiedNN ..)
    exact le_rfl
  high _ _ := le_max_left _ _
  transfer := by
    intro i S M g hp old
    have hu := widthOK k
    have hw : ((routeOf k b).site 0).val < Event.width k := b.1.isLt
    have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
    simp only [maskedFee,maskedExit,corrected]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nz j))
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro m hm
    exact maskStep hu hw 7 m (Partial.due i d m) defer safeDefer
      (verifiedNN q z d (routeOf k b) m) (nn m) (next m) S M g hp old

theorem maskedReplay (hq : n ≤ q) (v : Wave.valid q z) (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ b : Core k,∀ m,Bridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (verifiedSuffix q z d (routeOf k b) m) (V m)) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      maskedRaw (Event.width k) d V := by
  refine Cut.assemble k n 7 (28+d.val) (by omega) (by omega) _ (fun _ _ e => e)
    (maskedPoint k d hq v) (fun b => maskedResidual q z d (routeOf k b))
    (fun b => maskedOffer k n d V b nn (next b)) ?_
    (table (Event.width k) 7 (maskedExit (Event.width k) d V))
  intro b bit i g _
  simp only [maskedExit,corrected,le_refl]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
