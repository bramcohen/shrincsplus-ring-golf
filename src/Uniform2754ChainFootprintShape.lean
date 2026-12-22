import Uniform2754ChainFootprintLanes
import Uniform2754ChainPrefixProofUnify
import Alias29ContactsPairPack

/-! Restrict the fine price to degrees supported by its input factors.
    Group the two tags leading to the same raised continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Shape
open Sparse.Roll Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

theorem loadSum {H : Type} [Fintype H] [DecidableEq H] (p : Pick H) :
    load p false + load p true ≤ Fintype.card H := by
  have hd : Disjoint (univ.filter (fun i => p i = some false))
      (univ.filter (fun i => p i = some true)) := by
    simp only [Finset.disjoint_left,mem_filter]
    rintro i ⟨_,hf⟩ ⟨_,ht⟩
    rw [hf] at ht
    contradiction
  rw [load,load,← card_union_of_disjoint hd]
  exact card_le_univ _

theorem impossible (L : List Packed.Pair) (n d e : ℕ) (hle : d ≤ n) (he : e ≤ d)
    (hd : L.length < d) :
    (Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L = 0 := by
  have hl : Fintype.card (Fin L.length) ≤ n := by rw [Fintype.card_fin]; omega
  have cap : (∏ j, (1+L.get j false+L.get j true)) < Packed.base L := by
    simp [Packed.base,← Packed.point]
  obtain ⟨r,s,t⟩ := slotEq n d e hle he
  rw [← unpackAt,← show code L.get n (Packed.base L) = Packed.packed L n from Packed.point L _ _,
    getCode _ _ _ hl cap _ t,atDegree]
  apply sum_eq_zero
  intro p hp
  have hit := (mem_filter.mp hp).2
  have l := loadSum p
  rw [Fintype.card_fin] at l
  rw [← hit,address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)] at r
  rw [← hit,address,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega)] at s
  omega

theorem zeroRow (u b n k : ℕ) (L : List Packed.Pair) (H : ℕ → ℕ → Cell)
    (d : ℕ) (hle : d ≤ n) (hd : L.length < d) :
    row u b n k L H d = some 0 := by
  simp only [row]
  have z : ∀ e < d+1, (Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L = 0 :=
    fun e he => impossible _ _ _ _ hle (by omega) hd
  have f : ∀ g : ℕ → Cell, series (fun e =>
      times ((Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L) (g e)) (d+1) = some 0 := by
    intro g
    rw [← Blend.series_empty (d+1)]
    apply Blend.series_congr
    intro e he
    rw [z e he]
    rfl
  rw [f]
  simp [times]

theorem short (u b n k : ℕ) (L : List Packed.Pair) (cut : ℕ) (H : ℕ → ℕ → Cell) :
    batch u b n k L 0 (min cut (L.length+1)) H = batch u b n k L 0 cut H := by
  simp only [batch_eq,segment,Nat.min_zero,Nat.sub_zero,Nat.zero_add]
  apply Blend.truncate _ _ _ (by omega)
  intro d h g
  exact zeroRow _ _ _ _ _ _ _ (by omega) (by omega)

theorem detail_length (u b n : ℕ) (w : Window) (ok : w.k+w.x+w.y+w.z ≤ n) :
    (Packed.detail u b n w).length = n-w.k-w.x := by
  have h (D a t cnt : ℕ) : (Packed.cohort D a t cnt).length = cnt := by
    cases cnt <;> simp [Packed.cohort]
  simp only [Packed.detail,List.length_append,List.length_replicate,h]
  omega

abbrev Rules := List (ℕ × Bool × ℕ × ℕ)

def push (v : ℕ) (o : Bool) (a s : ℕ) (xs : Rules) :=
  if v = 0 then xs else (v,o,a,s)::xs

def rules (G : Gain) : ℕ → Rules
  | 0 => []
  | s+1 => push (G true 1 s + G true 2 s) true 2 s
    (push (G false 1 s + G false 2 s) false 2 s
    (push (G true 0 s) true 0 s
    (push (G false 0 s) false 0 s (rules G s))))

def dot (S : Slots) : Rules → Cell
  | [] => some 0
  | (v,o,a,s)::xs => Sparse.Roll.fuse (dot S xs) v (S o a s)

def common (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) :=
  Sparse.Roll.put k fun k => Sparse.Roll.put e fun e => Sparse.Roll.put l fun l => Sparse.Roll.flag i fun i =>
    dot S (rules (atCell A N k e l i) (k+(e+l)+1))

def coeff (n : ℕ) (L : List Packed.Pair) (d e : ℕ) :=
  (Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L

def factor (u b n k d : ℕ) :=
  den u b ^ (n-d) * ((16*Paths.radix b)^(n-(k+d)))

def small (u b n k : ℕ) (L : List Packed.Pair) (stop : ℕ) (H : ℕ → ℕ → Cell) :=
  series (fun d => times (factor u b n k d) (Sparse.Roll.evalTerms (coeff n L d)
    (fun e => H e (d-e)) (d+1))) stop

section
variable (u b n N : ℕ) (A : Deck) (P : PartialPage)

def fine (w : Window) (i : Bool) (cut : ℕ) :=
  Sparse.Roll.put w.k fun k => Sparse.Roll.put w.y fun y => Sparse.Roll.put w.z fun z =>
  Sparse.Roll.put w.ty fun ty => Sparse.Roll.put w.tz fun tz => Sparse.Roll.put (n-k-w.x-y-z) fun old =>
  let L := Packed.cohort (den u b) 2 ty y ++ (Packed.cohort (den u b) 3 tz z ++
    List.replicate old (Packed.old u b))
  small u b n k L (min cut (n-k-w.x+1)) (fun e l =>
    Sparse.Roll.put (k+(e+l)) fun m =>
    Sparse.Roll.put w.x fun x => Sparse.Roll.put (min w.y (n-x-m)) fun y =>
    Sparse.Roll.put (Badges.raise w.tx) fun tx => Sparse.Roll.put (Badges.raise (if y=0 then 0 else w.ty)) fun ty =>
      common A N k e l i (fun o a s => P.kept o ⟨s,m-s,x,y,a,tx,ty⟩))

end

theorem push_eq (S : Slots) (v : ℕ) (o : Bool) (a s : ℕ) (xs : Rules) :
    dot S (push v o a s xs) = add (dot S xs) (times v (S o a s)) := by
  by_cases hv : v=0
  · rw [push,if_pos hv,hv]
    exact (Sparse.Roll.add_zero _).symm
  · rw [push,if_neg hv,dot,Sparse.Roll.fuse_eq _ _ _ hv]

theorem group (h a b c d e f : Cell) :
    add (add (add (add h a) b) (add c e)) (add d f) =
      add (add (add (add (add (add h a) b) c) d) e) f := by
  simp only [Blend.plus_comm,Blend.plus_left]

theorem rules_eq (G : Gain) (S : Slots) (m : ℕ) :
    dot S (rules G m) = series (fun j => times (_root_.Alias29.PairLite.flat G j)
      (cellAt (fun o a s => S o (Badges.raise a) s) j)) (m*6) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rules,push_eq,push_eq,push_eq,push_eq,ih,Nat.succ_mul]
    simp only [series,_root_.Alias29.PairLite.flat,cellAt,Blend.sum_scale]
    have rem (j : ℕ) : (m*6+j)%2 = j%2 := by omega
    have d6 (j : ℕ) : (m*6+j)/6 = m+j/6 := by omega
    simp only [rem,d6,Nat.mul_add_mod_self_right,Nat.mul_mod_left,
      show m*6%2 = 0 by omega,Nat.mul_div_cancel _ (by decide : 0 < 6),
      Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
    exact group _ _ _ _ _ _ _

theorem common_eq (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) :
    common A N k e l i S = contract A N k e l i (fun o a s => S o (Badges.raise a) s) := by
  simp only [common,Sparse.Roll.put_eq,Sparse.Roll.flag_eq,contract,rules_eq]

theorem small_eq (u b n k : ℕ) (L : List Packed.Pair)
    (stop : ℕ) (H : ℕ → ℕ → Cell) (hs : stop ≤ n+1) :
    small u b n k L stop H = batch u b n k L 0 stop H := by
  simp only [small,batch_eq,segment,Nat.min_zero,Nat.zero_add,Nat.sub_zero,min_eq_right hs]
  apply Blend.series_congr
  intro d hd
  rw [factor,Sparse.Roll.times_mul,Sparse.Roll.terms_eq,Blend.series_scale,row]
  apply congrArg (times (den u b ^ (n-d)))
  apply Blend.series_congr
  intro e he
  simp only [coeff,show k+e+(d-e)=k+d by omega,← Sparse.Roll.times_mul,Nat.mul_comm]

theorem fine_eq (u b n N : ℕ) (A : Deck) (P : PartialPage) (w : Window) (i : Bool) (cut : ℕ)
    (ok : w.k+w.x+w.y+w.z ≤ n) :
    fine u b n N A P w i cut = Sparse.Roll.fine u b n N A (raisePage P) w i cut := by
  simp only [fine,Sparse.Roll.put_eq,common_eq,Sparse.Roll.fine,Sparse.Roll.common_eq]
  rw [small_eq _ _ _ _ _ _ _ (by omega),
    show n-w.k-w.x+1 = (Packed.detail u b n w).length+1 by rw [detail_length u b n w ok]]
  exact short u b n w.k (Packed.detail u b n w) cut _

def quick (u b n N : ℕ) (A : Deck) (P : PartialPage) (w : Window) (i : Bool) (cut : ℕ) :=
  Sparse.Roll.put cut fun c =>
    if c = 0 then Lanes.pool u b n N A P w.k (w.x+w.y+w.z) i 0
    else if n-w.k < c then fine u b n N A P w i c
    else add (fine u b n N A P w i c) (Lanes.pool u b n N A P w.k (w.x+w.y+w.z) i c)

def shared (u b n N : ℕ) (A : Deck) (C : Switches) (P : PartialPage) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1) (quick u b n N A P w i (C b i w))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (Lanes.pool u b n N A P k r i 0) else none

def normal (P : PartialPage) : PartialPage where
  kept := P.kept
  other := (Sparse.Roll.remember P).other

def stage (u n N v b : ℕ) (A : Deck) (C : Switches) (P : PartialPage) :=
  normal (pad (shared u b n N A C P) v)

def seven (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (v : ℕ) (P : PartialPage) :=
  let p₇ := Sparse.Roll.remember P
  let p₆ := stage u n N v 6 (A 4) C p₇
  let p₅ := stage u n N v 5 (A 4) C p₆
  let p₄ := stage u n N v 4 (A 4) C p₅
  let p₃ := stage u n N v 3 (A 4) C p₄
  let p₂ := stage u n N v 2 (A 4) C p₃
  let p₁ := stage u n N v 1 (A 1) C p₂
  stage u n N v 0 (A 0) C p₁

theorem pool_raise (u b n N : ℕ) (A : Deck) (P : PartialPage) (k r : ℕ) (i : Bool) (cut : ℕ) :
    Lanes.pool u b n N A P k r i cut = Lanes.pool u b n N A (raisePage P) k r i cut := by
  rw [Lanes.pool_eq]
  rfl

theorem quick_eq (u b n N : ℕ) (A : Deck) (P : PartialPage) (w : Window) (i : Bool) (cut : ℕ)
    (ok : w.k+w.x+w.y+w.z ≤ n) :
    quick u b n N A P w i cut =
      add (Sparse.Roll.fine u b n N A (raisePage P) w i cut)
        (Lanes.pool u b n N A (raisePage P) w.k (w.x+w.y+w.z) i cut) := by
  rw [quick,Sparse.Roll.put_eq]
  split
  · rename_i h
    subst cut
    rw [pool_raise,Blend.plus_comm]
    simp only [Sparse.Roll.fine,Sparse.Roll.put_eq,batch,Nat.min_zero,Nat.sub_zero,series,Sparse.Roll.add_zero]
  · rw [fine_eq _ _ _ _ _ _ _ _ _ ok,pool_raise]
    split
    · rename_i h
      have z : n-w.k+1-min (n+1) cut=0 := by omega
      simp only [Lanes.pool,Sparse.Roll.put_eq,z,Sparse.Roll.evalTerms,Sparse.Roll.add_zero]
    · rfl

theorem shared_eq (u b n N : ℕ) (A : Deck) (C : Switches) (P : PartialPage) :
    shared u b n N A C P = Lanes.shared u b n N A C (raisePage P) := by
  rw [shared,Lanes.shared]
  congr 1
  · funext i w
    split
    · rename_i ok
      rw [quick_eq _ _ _ _ _ _ _ _ _ ok]
    · rfl

theorem normal_eq (P : PartialPage) : normal P = P := by
  rw [normal,Sparse.Roll.remember_eq]

theorem stage_eq : stage = Lanes.stage := by
  funext u n N v b A C P
  rw [stage,Lanes.stage,normal_eq,Sparse.Roll.remember_eq,shared_eq]

theorem seven_eq (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (v : ℕ) (P : PartialPage)
    (h₂ : A 2 = A 4) (h₃ : A 3 = A 4) (h₅ : A 5 = A 4) (h₆ : A 6 = A 4) :
    seven u n N A C v P = Sparse.Roll.run u n N A C 7 v P 7 := by
  rw [← Lanes.seven_eq u n N A C v P h₂ h₃ h₅ h₆]
  simp only [seven,Lanes.seven,stage_eq]

#print axioms seven_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Shape
