import Uniform2754OrdinaryHistoryJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {a w : Path} {i l j : ℕ} {x : ℤ}

theorem sameRelease (rel : Released a w (i+1) 4)
    (m : markAt a w i j x) : 8 ≤ j := by
  by_contra! lt
  obtain ⟨d,k,_,u,v⟩ := rel
  have r := origin w i
  obtain ⟨z,e,lo,hi⟩ : ∃ z : ℤ, (frame w i).atSite 0 (a.site (i+1)) z ∧
      -5 ≤ z ∧ z ≤ 5 := by
    cases b : (frame w i).reverse
    · refine ⟨1+d,?_,by omega,by omega⟩
      simp only [FrameOf.atSite,orient,b,Geometry.same,Bool.false_eq_true,↓reduceIte,size,pow_zero,one_mul] at r k ⊢
      omega
    refine ⟨1-d,?_,by omega,by omega⟩
    simp only [FrameOf.atSite,orient,b,Geometry.same,↓reduceIte,size,pow_zero,one_mul] at r k ⊢
    omega
  have y := FrameOf.advanceSite (p:=unitTape a) (a:=()) (t:=i+1) e j
  rw [Nat.zero_add] at y
  have h := size_mono (show j≤7 by omega)
  change size j ≤ 128 at h
  exact excludeMark (r:=5) (n:=0) (by change -6*1 < z;omega) (by change z < 6*1;omega)
    y ⟨x,m.1,m.2.1,m.2.2.symm⟩ (by rw [Nat.zero_add];omega)

theorem mutedAge {outer bit : Bool} {d : Fin 4} (early : i ≤ d.val)
    (e : Choice.Matches a w 28 (.muted i outer bit))
    (m : markAt a w (28+d.val) j x) : 8+i ≤ d.val+j := by
  have rel := Choice.released e (by simp [Choice.shape]) (by
    simp only [Choice.shape,Run.atSlot];split <;> decide)
  have rr : Released a w (28+i+1) 4 := by
    rw [Nat.add_assoc]
    obtain ⟨y,h,p,lo,hi⟩ := rel
    refine ⟨y,h,p,?_,?_⟩ <;> simp only [Choice.radius] at lo hi <;> split at lo <;>
      split at hi <;> omega
  rcases early.eq_or_lt with eq|lt
  · subst i
    have := sameRelease rr m
    omega
  have := (limits (i:=28+d.val) (j:=j) (x:=x) (rev:= !w.dir (28+d.val))
    (by omega) rr m).1 (by decide)
  omega

def before (r : Choice) (d : Fin 4) := ∀ i o b,r=.muted i o b → i ≤ d.val

theorem notFreeAge {r : Choice} {d : Fin 4}
    (e : Choice.Matches a w 28 r) (early : before r d) (used : r ≠ .plain .dark)
    (m : markAt a w (28+d.val) j x) (small : j ≤ 8) (nx : x < size j) : 8 ≤ d.val+j := by
  cases r with
  | muted i o b => exact (Nat.le_add_right 8 i).trans (mutedAge (early i o b rfl) e m)
  | plain r =>
    have ex : exposed a w 28 d := by
      left
      intro dark
      have ne : r ≠ .dark := fun h => used (congrArg Choice.plain h)
      obtain ⟨_,x,y⟩ := Run.span (r:=r) e.1.1 ne
      exact Run.definite (r:=r) e.1.1 le_rfl x (((e.1.2 _ (x.trans_le y)).symm.trans
        (dark.2 _ (x.trans_le y))))
    have := clash ex m nx small
    omega

theorem mutedCap {r : Choice} {d : Fin 4}
    (e : Choice.Matches a w 28 r) (early : before r d) (used : r ≠ .plain .dark)
    (m : markAt a w (28+d.val) j x) (small : j ≤ 8) (nx : x < size j) (width : ℕ) :
    Wave.amount width 10 j x - 2 ≤ 2^(d.val+2)-2 := by
  have := notFreeAge e early used m small nx
  exact Nat.sub_le_sub_right ((Wave.widthLimit _ _ _ _ (by omega : j<10)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

omit [Fintype H] [DecidableEq H] in
theorem pickedBefore {g : H → Status} {u b : ℕ} {f : Fin 4 → Bool} {d : Fin 4}
    {m : Paired.Mask} {incoming : Bool} (e : Labeling (Partial.due incoming d m) H)
    (t : Paired.Choices g u b f (Paired.role e)) (j : H) : before (Paired.picked t j) d := by
  intro i o c eq
  have h : Choice.muted i o c ∈ Paired.offers (g j) u b f (Paired.role e j) :=
    eq ▸ List.get_mem _ _
  unfold Paired.role at h
  split at h
  · rename_i x
    let l := x.choose.1
    have v : l.val.val ≤ d.val := Partial.cutoff incoming d m l.val l.property
    have k : ∀ (z y : Bool),Choice.muted i o c ∈ Choice.reserved l.val.val z y → i=l.val.val := by
      intro z y n
      unfold Choice.reserved at n
      split at n
      · simp at n;tauto
      obtain ⟨r,_,a⟩ := List.mem_map.mp n
      split at a
      · cases a; rfl
      contradiction
    change Choice.muted i o c ∈ Paired.offers (g j) u b f (some (l.val,x.choose.2)) at h
    simp only [Paired.offers] at h
    split at h
    · contradiction
    rw [k _ _ h]
    exact v
  simp [Paired.offers] at h

#print axioms pickedBefore
#print axioms mutedCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
