import Uniform2754OutsideTripleAheadPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
open Finset Contacts Batch Function Tensor Repair Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {k : Fin 3} {m u : ℕ} {x y : Ticket}

def fixed (k : Fin 3) (m : ℕ) (x y : Ticket) :=
  (draw k x).2 = (draw k y).2 ∧
  (∀ i : Fin 44, m ≤ i.val → (draw k x).1.2 i = (draw k y).1.2 i) ∧
  (Event.path k x).site m = (Event.path k y).site m

theorem later (h : fixed k m x y) (a : ℕ) (ha : m ≤ a) (hi : a ≤ 44) :
    (Event.path k x).site a = (Event.path k y).site a := by
  induction a,ha using Nat.le_induction with
  | base => exact h.2.2
  | succ a ha ih =>
    have e : (Event.path k x).dir a = (Event.path k y).dir a :=
      h.2.1 ⟨a,by omega⟩ ha
    rw [Path.follows,Path.follows,ih (by omega),e]

private def code (w : Fin u × Bits m) : Fin (u*2^m) :=
  ⟨w.1.val*2^m + encode m w.2,flatten_lt w.1.isLt w.2⟩

private theorem inj : Injective (code (u:=u) (m:=m)) := by
  intro v z eq
  have e := congrArg Fin.val eq
  dsimp only [code] at e
  rcases lt_trichotomy v.1.val z.1.val with l|l|l
  · have := flatten_lt l v.2;omega
  · refine Prod.ext (Fin.ext l) (faithful _ ?_)
    rw [l] at e
    exact Nat.add_left_cancel e
  have := flatten_lt l z.2;omega

private theorem surj : Surjective (code (u:=u) (m:=m)) :=
  ((Fintype.bijective_iff_injective_and_card (code (u:=u) (m:=m))).mpr
    ⟨inj,by rw [Fintype.card_prod,bitCount,Fintype.card_fin,Fintype.card_fin]⟩).2

def replace (k : Fin 3) (m : ℕ) (x : Ticket) (w : Fin (Event.width k) × Bits m) :=
  (draw k).symm ((w.1,fun i => if h : i.val < m then w.2 ⟨i.val,h⟩
    else (draw k x).1.2 i),(draw k x).2)

def key (k : Fin 3) (m : ℕ) (x : Ticket) := ((draw k x).1.1,read (Event.path k x) 0 m)

theorem recovered (hm : m ≤ 44) (x : Ticket) (w : Fin (Event.width k) × Bits m) :
    key k m (replace k m x w) = w := by
  apply Prod.ext
  · simp only [key,replace,Equiv.apply_symm_apply]
  funext i
  simp only [key,read,zero_add]
  let l : Fin 44 := ⟨i.val,by omega⟩
  change (draw k (replace k m x w)).1.2 l = w.2 i
  unfold replace
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [dif_pos (show l.val < m by dsimp [l]; omega)]

theorem endKey (k : Fin 3) (m : ℕ) (x : Ticket) :
    ((Event.path k x).site m).val = (code (key k m x)).val % 2049 := by
  have h := position (Event.path k x) 0 m
  rw [zero_add] at h
  exact h

private theorem imageBound {A : Type} [Fintype A] (S : Finset ℕ) (P : A → Prop)
    (f : ℕ → A) (loc : ∀ a ∈ S,P (f a))
    (inj : ∀ a ∈ S,∀ b ∈ S,f a=f b → a=b) : S.card ≤ (univ.filter P).card :=
  card_le_card_of_injOn f (fun a h => mem_filter.mpr ⟨mem_univ _,loc a h⟩) inj

theorem count (k : Fin 3) {m : ℕ} (hm : m ≤ 44) (x : Ticket) :
    (Event.width k*2^m / 2049) ≤ (univ.filter (fixed k m x)).card := by
  let z := (Event.path k x).site m
  let S := band 0 (Event.width k*2^m) z.val
  have get : ∀ a ∈ S, ∃ w : Fin (Event.width k) × Bits m, (code w).val = a := by
    intro a h
    have l := (mem_Ico.mp (mem_filter.mp h).1).2
    obtain ⟨w,e⟩ := surj (u:=Event.width k) (m:=m) ⟨a,by omega⟩
    exact ⟨w,congrArg Fin.val e⟩
  let _ : Nonempty (Fin (Event.width k) × Bits m) := ⟨key k m x⟩
  choose! word hw using get
  refine le_trans (show Event.width k*2^m / 2049 ≤ S.card from bandMin 0 _ z.val z.isLt) ?_
  refine imageBound S (fixed k m x) (fun a => replace k m x (word a)) ?_ ?_
  · intro a ha
    refine ⟨?_,?_,?_⟩
    · simp only [replace,Equiv.apply_symm_apply]
    · intro i hi
      unfold replace
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [dif_neg (not_lt.mpr hi)]
    apply Fin.ext
    rw [endKey k m (replace k m x (word a)),recovered hm,hw a ha]
    exact (mem_filter.mp ha).2.symm
  intro a ha b hb e
  have r := congrArg (key k m) e
  rw [recovered hm,recovered hm] at r
  exact (hw a ha).symm.trans ((congrArg (fun w => (code w).val) r).trans (hw b hb))

#print axioms count
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
