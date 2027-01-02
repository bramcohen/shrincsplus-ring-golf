import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleReturnSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
section
def outside (k : Fin 3) (s : ℕ) (x y : Ticket) :=
  (draw k x).1.1 = (draw k y).1.1 ∧ (draw k x).2 = (draw k y).2 ∧
    (∀ i : Fin 44, (i.val < s ∨ s+22 ≤ i.val) →
      (draw k x).1.2 i = (draw k y).1.2 i)

def same (k : Fin 3) (s : ℕ) (x y : Ticket) :=
  outside k s x y ∧ (Event.path k x).site (s+22) = (Event.path k y).site (s+22)

variable {k : Fin 3} {s : ℕ} {x y z : Ticket}

theorem start (h : outside k s x y) (hs : s+22 ≤ 44) :
    (Event.path k x).site s = (Event.path k y).site s := by
  have bits : read (Event.path k x) 0 s = read (Event.path k y) 0 s := by
    funext i
    unfold read
    rw [zero_add]
    exact h.2.2 ⟨i.val,by omega⟩ (Or.inl i.isLt)
  have init : (Event.path k x).site 0 = (Event.path k y).site 0 :=
    by
      have e := congrArg Fin.val h.1
      exact Fin.ext e
  apply Fin.ext
  have a := position (Event.path k x) 0 s
  have b := position (Event.path k y) 0 s
  rw [zero_add,bits,init] at a
  rw [zero_add] at b
  exact a.trans b.symm

private theorem halfEq {a : ℕ} {p q : Path} (u : p.site a = q.site a)
    (v : p.site (a+11) = q.site (a+11)) :
    read p a 11 = read q a 11 := by
  have e := congrArg Fin.val v
  rw [position,position,u] at e
  apply faithful
  have l := small 11 (read p a 11)
  have r := small 11 (read q a 11)
  norm_num at l r e
  omega

theorem unique (h : same k s x z) (g : same k s y z) (hs : s+22 ≤ 44)
    (mid : (Event.path k x).site (s+11) = (Event.path k y).site (s+11)) : x=y := by
  have a := halfEq ((start h.1 hs).trans (start g.1 hs).symm) mid
  have b := halfEq mid (show (Event.path k x).site (s+11+11) = (Event.path k y).site (s+11+11)
    from h.2.trans g.2.symm)
  apply (draw k).injective
  refine Prod.ext (Prod.ext (h.1.1.trans g.1.1.symm) ?_) (h.1.2.1.trans g.1.2.1.symm)
  funext i
  by_cases o : i.val < s ∨ s+22 ≤ i.val
  · exact (h.1.2.2 i o).trans (g.1.2.2 i o).symm
  change (Event.path k x).dir i.val = (Event.path k y).dir i.val
  by_cases l : i.val < s+11
  · have d := congrFun a ⟨i.val-s,by omega⟩
    simpa only [read,show s+(i.val-s) = i.val by omega] using d
  have d := congrFun b ⟨i.val-(s+11),by omega⟩
  simpa only [read,show s+11+(i.val-(s+11)) = i.val by omega] using d

#print axioms unique
end

private def code (w : Bits 22) : Fin (2^22) := ⟨encode 22 w,small _ _⟩
private theorem surj : Surjective code :=
  ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨fun _ _ e => faithful 22 (congrArg Fin.val e),by rw [bitCount,Fintype.card_fin]⟩).2

def replace (k : Fin 3) (s : ℕ) (x : Ticket) (w : Bits 22) :=
  (draw k).symm (((draw k x).1.1,fun i =>
    if h : s ≤ i.val ∧ i.val < s+22 then w ⟨i.val-s,by omega⟩
    else (draw k x).1.2 i),(draw k x).2)

theorem still (k : Fin 3) (s : ℕ) (x : Ticket) (w : Bits 22) :
    outside k s x (replace k s x w) := by
  unfold outside replace
  rw [Equiv.apply_symm_apply]
  refine ⟨rfl,rfl,?_⟩
  intro i h
  dsimp only
  rw [dif_neg (show ¬ (s ≤ i.val ∧ i.val < s+22) by omega)]

theorem reads (k : Fin 3) {s : ℕ} (hs : s+22 ≤ 44) (x : Ticket) (w : Bits 22) :
    read (Event.path k (replace k s x w)) s 22 = w := by
  funext i
  let l : Fin 44 := ⟨s+i.val,by omega⟩
  change (draw k (replace k s x w)).1.2 l = w i
  unfold replace
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [dif_pos (show s ≤ l.val ∧ l.val < s+22 by dsimp [l]; omega)]
  exact congrArg w (Fin.ext (by dsimp [l]; omega))

private theorem imageBound {A : Type} [Fintype A] (S : Finset ℕ) (P : A → Prop)
    (f : ℕ → A) (loc : ∀ a ∈ S,P (f a))
    (inj : ∀ a ∈ S,∀ b ∈ S,f a=f b → a=b) : S.card ≤ (univ.filter P).card :=
  card_le_card_of_injOn f (fun a h => mem_filter.mpr ⟨mem_univ _,loc a h⟩) inj

theorem count (k : Fin 3) {s : ℕ} (hs : s+22 ≤ 44) (x : Ticket) :
    2047 ≤ (univ.filter (same k s x)).card := by
  let p := Event.path k x
  let base := (p.site s).val * 2^22
  let z := p.site (s+22)
  let S := band base (2^22) z.val
  have get : ∀ a ∈ S, ∃ w : Bits 22, base + encode 22 w = a := by
    intro a h
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp h).1
    obtain ⟨w,e⟩ := surj ⟨a-base,by omega⟩
    have d : encode 22 w = a-base := congrArg Fin.val e
    exact ⟨w,by omega⟩
  choose! word hw using get
  refine le_trans (show 2047 ≤ S.card from bandMin base (2^22) z.val z.isLt) ?_
  refine imageBound S (same k s x) (fun a => replace k s x (word a)) ?_ ?_
  · intro a ha
    have h := still k s x (word a)
    unfold same
    refine ⟨h,?_⟩
    apply Fin.ext
    rw [position (Event.path k (replace k s x (word a))) s 22,←start h hs,reads k hs]
    change z.val = (base+encode 22 (word a))%2049
    rw [hw a ha]
    exact (mem_filter.mp ha).2.symm
  · intro a ha b hb e
    have u := congrArg (fun y => read (Event.path k y) s 22) e
    rw [reads k hs,reads k hs] at u
    exact (hw a ha).symm.trans ((congrArg (fun v => base+encode 22 v) u).trans (hw b hb))

#print axioms count
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
