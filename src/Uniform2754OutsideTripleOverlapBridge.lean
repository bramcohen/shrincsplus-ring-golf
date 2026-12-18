import Uniform2754OutsideTripleOwnerRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def outside (k : Fin 3) (s m : ℕ) (x y : Ticket) :=
  (draw k x).1.1 = (draw k y).1.1 ∧ (draw k x).2 = (draw k y).2 ∧
    (∀ i : Fin 44, (i.val < s ∨ s+m ≤ i.val) →
      (draw k x).1.2 i = (draw k y).1.2 i)

def fixed (k : Fin 3) (s m : ℕ) (x y : Ticket) :=
  outside k s m x y ∧ (Event.path k x).site (s+m) = (Event.path k y).site (s+m)

variable {k : Fin 3} {s m : ℕ} {x y z : Ticket}

theorem start (h : outside k s m x y) (hs : s+m ≤ 44) :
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

theorem earlier (h : fixed k s m x y) (endp : s+m ≤ 44) (u : ℕ) (hu : u ≤ s) :
    (Event.path k x).site u = (Event.path k y).site u := by
  apply start (m:=s+m-u) _ (by omega)
  exact ⟨h.1.1,h.1.2.1,fun i hi => h.1.2.2 i (by omega)⟩

theorem later (h : fixed k s m x y) (u : ℕ) (hu : s+m ≤ u) (u44 : u ≤ 44) :
    (Event.path k x).site u = (Event.path k y).site u := by
  induction u, hu using Nat.le_induction with
  | base => exact h.2
  | succ u hu ih =>
    have b : (Event.path k x).dir u = (Event.path k y).dir u :=
      h.1.2.2 ⟨u,by omega⟩ (Or.inr hu)
    rw [Path.follows,Path.follows,ih (by omega),b]

private def code (w : Bits m) : Fin (2^m) := ⟨encode m w,small _ _⟩
private theorem surj : Surjective (code (m:=m)) :=
  ((Fintype.bijective_iff_injective_and_card (code (m:=m))).mpr
    ⟨fun _ _ e => faithful m (congrArg Fin.val e),by rw [bitCount,Fintype.card_fin]⟩).2

def replace {m : ℕ} (k : Fin 3) (s : ℕ) (x : Ticket) (w : Bits m) :=
  (draw k).symm (((draw k x).1.1,fun i =>
    if h : s ≤ i.val ∧ i.val < s+m then w ⟨i.val-s,by omega⟩
    else (draw k x).1.2 i),(draw k x).2)

theorem still {m : ℕ} (k : Fin 3) (s : ℕ) (x : Ticket) (w : Bits m) :
    outside k s m x (replace k s x w) := by
  unfold outside replace
  rw [Equiv.apply_symm_apply]
  refine ⟨rfl,rfl,?_⟩
  intro i h
  dsimp only
  rw [dif_neg (show ¬ (s ≤ i.val ∧ i.val < s+m) by omega)]

theorem reads (k : Fin 3) {s m : ℕ} (hs : s+m ≤ 44) (x : Ticket) (w : Bits m) :
    read (Event.path k (replace k s x w)) s m = w := by
  funext i
  let l : Fin 44 := ⟨s+i.val,by omega⟩
  change (draw k (replace k s x w)).1.2 l = w i
  unfold replace
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [dif_pos (show s ≤ l.val ∧ l.val < s+m by dsimp [l]; omega)]
  exact congrArg w (Fin.ext (by dsimp [l]; omega))

private theorem imageBound {A : Type} [Fintype A] (S : Finset ℕ) (P : A → Prop)
    (f : ℕ → A) (loc : ∀ a ∈ S,P (f a))
    (inj : ∀ a ∈ S,∀ b ∈ S,f a=f b → a=b) : S.card ≤ (univ.filter P).card :=
  card_le_card_of_injOn f (fun a h => mem_filter.mpr ⟨mem_univ _,loc a h⟩) inj

theorem count (k : Fin 3) {s m : ℕ} (hs : s+m ≤ 44) (x : Ticket) :
    2^m / 2049 ≤ (univ.filter (fixed k s m x)).card := by
  let p := Event.path k x
  let base := (p.site s).val * 2^m
  let z := p.site (s+m)
  let S := band base (2^m) z.val
  have get : ∀ a ∈ S, ∃ w : Bits m, base + encode m w = a := by
    intro a h
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp h).1
    obtain ⟨w,e⟩ := surj (m:=m) ⟨a-base,by omega⟩
    have d : encode m w = a-base := congrArg Fin.val e
    exact ⟨w,by omega⟩
  choose! word hw using get
  refine le_trans (show 2^m / 2049 ≤ S.card from bandMin base (2^m) z.val z.isLt) ?_
  refine imageBound S (fixed k s m x) (fun a => replace k s x (word a)) ?_ ?_
  · intro a ha
    have h := still k s x (word a)
    unfold fixed
    refine ⟨h,?_⟩
    apply Fin.ext
    rw [position (Event.path k (replace k s x (word a))) s m,←start h hs,reads k hs]
    change z.val = (base+encode m (word a))%2049
    rw [hw a ha]
    exact (mem_filter.mp ha).2.symm
  · intro a ha b hb e
    have u := congrArg (fun y => read (Event.path k y) s m) e
    rw [reads k hs,reads k hs] at u
    exact (hw a ha).symm.trans ((congrArg (fun v => base+encode m v) u).trans (hw b hb))

#print axioms count
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge
