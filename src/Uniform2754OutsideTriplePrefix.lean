import Uniform2754OutsideTripleWindowBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def fixed (k : Fin 3) (m : ℕ) (x y : Ticket) :=
  (draw k x).1.1 = (draw k y).1.1 ∧ (draw k x).2 = (draw k y).2 ∧
  (∀ i : Fin 44, m ≤ i.val → (draw k x).1.2 i = (draw k y).1.2 i) ∧
  (Event.path k x).site m = (Event.path k y).site m

variable {k : Fin 3} {m : ℕ} {x y z : Ticket}

theorem later (h : fixed k m x y) (u : ℕ) (hu : m ≤ u) (u44 : u ≤ 44) :
    (Event.path k x).site u = (Event.path k y).site u := by
  induction u, hu using Nat.le_induction with
  | base => exact h.2.2.2
  | succ u hu ih =>
    have b : (Event.path k x).dir u = (Event.path k y).dir u :=
      h.2.2.1 ⟨u,by omega⟩ hu
    rw [Path.follows,Path.follows,ih (by omega),b]

theorem midUnique (h : fixed k m x z) (g : fixed k m y z) (hm : m ≤ 22)
    (mid : (Event.path k x).site 11 = (Event.path k y).site 11) : x=y := by
  have aux {x z : Ticket} (p : fixed k m x z) : same k 0 x z :=
    ⟨⟨p.1,p.2.1,fun i hi => p.2.2.1 i (by omega)⟩,later p 22 hm (by decide)⟩
  exact unique (aux h) (aux g) (by decide) mid

private def code (w : Bits m) : Fin (2^m) := ⟨encode m w,small _ _⟩
private theorem surj : Surjective (code (m:=m)) :=
  ((Fintype.bijective_iff_injective_and_card (code (m:=m))).mpr
    ⟨fun _ _ e => faithful m (congrArg Fin.val e),by rw [bitCount,Fintype.card_fin]⟩).2

def replace (k : Fin 3) (m : ℕ) (x : Ticket) (w : Bits m) :=
  (draw k).symm (((draw k x).1.1,fun i =>
    if h : i.val < m then w ⟨i.val,by omega⟩
    else (draw k x).1.2 i),(draw k x).2)

theorem still (k : Fin 3) (m : ℕ) (x : Ticket) (w : Bits m) :
    (draw k x).1.1 = (draw k (replace k m x w)).1.1 ∧ (draw k x).2 = (draw k (replace k m x w)).2 ∧
    (∀ i : Fin 44, m ≤ i.val → (draw k x).1.2 i = (draw k (replace k m x w)).1.2 i) := by
  unfold replace
  rw [Equiv.apply_symm_apply]
  refine ⟨rfl,rfl,?_⟩
  intro i h
  dsimp only
  rw [dif_neg (show ¬ (i.val < m) by omega)]

theorem reads (k : Fin 3) {m : ℕ} (hs : m ≤ 44) (x : Ticket) (w : Bits m) :
    read (Event.path k (replace k m x w)) 0 m = w := by
  funext i
  let l : Fin 44 := ⟨i.val,by omega⟩
  simp only [read,zero_add]
  change (draw k (replace k m x w)).1.2 l = w i
  unfold replace
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [dif_pos (show l.val < m by dsimp [l]; omega)]

private theorem imageBound {A : Type} [Fintype A] (S : Finset ℕ) (P : A → Prop)
    (f : ℕ → A) (loc : ∀ a ∈ S,P (f a))
    (inj : ∀ a ∈ S,∀ b ∈ S,f a=f b → a=b) : S.card ≤ (univ.filter P).card :=
  card_le_card_of_injOn f (fun a h => mem_filter.mpr ⟨mem_univ _,loc a h⟩) inj

theorem count (k : Fin 3) {m : ℕ} (hs : m ≤ 44) (x : Ticket) :
    (2^m / 2049) ≤ (univ.filter (fixed k m x)).card := by
  let p := Event.path k x
  let base := (p.site 0).val * 2^m
  let z := p.site (m)
  let S := band base (2^m) z.val
  have get : ∀ a ∈ S, ∃ w : Bits m, base + encode m w = a := by
    intro a h
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp h).1
    obtain ⟨w,e⟩ := surj (m:=m) ⟨a-base,by omega⟩
    have d : encode m w = a-base := congrArg Fin.val e
    exact ⟨w,by omega⟩
  choose! word hw using get
  refine le_trans (show (2^m / 2049) ≤ S.card from bandMin base (2^m) z.val z.isLt) ?_
  refine imageBound S (fixed k m x) (fun a => replace k m x (word a)) ?_ ?_
  · intro a ha
    have h := still k m x (word a)
    refine ⟨h.1,h.2.1,h.2.2,?_⟩
    apply Fin.ext
    have st : (Event.path k (replace k m x (word a))).site 0 = p.site 0 :=
      by have d := congrArg Fin.val h.1.symm; exact Fin.ext d
    have r := position (Event.path k (replace k m x (word a))) 0 m
    rw [zero_add,st,reads k hs] at r
    rw [r]
    change z.val = (base+encode m (word a))%2049
    rw [hw a ha]
    exact (mem_filter.mp ha).2.symm
  · intro a ha b hb e
    have u := congrArg (fun y => read (Event.path k y) 0 m) e
    rw [reads k hs,reads k hs] at u
    exact (hw a ha).symm.trans ((congrArg (fun v => base+encode m v) u).trans (hw b hb))

#print axioms count
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
