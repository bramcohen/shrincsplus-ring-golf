import Uniform2754OutsideTripleWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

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
