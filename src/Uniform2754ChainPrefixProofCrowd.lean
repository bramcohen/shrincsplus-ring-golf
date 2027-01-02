import Uniform2754ChainPrefixProofPacketBack
import Uniform2754ChainPrefixProofTriangle
import Uniform2754ChainPrefixProofBeginning
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
noncomputable section
open Contacts Paths Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Alias29.Radix

def Joint {X : Type} (f g h : X → ℕ) := ∀ x, f x+g x ≤ h x

theorem joinMarks (m : Mask) (P T : ℕ) {f g h : ℕ → ℕ} (ok : Joint f g h) :
    marks m P T f + marks m P T g ≤ marks m P T h := by
  unfold marks
  split
  · rw [←mul_add]
    exact Nat.mul_le_mul_left _ (ok _)
  rw [add_add_add_comm,←mul_add,←mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (ok _)) (Nat.mul_le_mul_left _ (ok _))

theorem joinTotal (u b k : ℕ) (p : Bool → ℕ) (i : Bool)
    {F G H : Mask → ℕ → ℕ → ℕ} (ok : ∀ d t s, F d t s+G d t s ≤ H d t s) :
    subtotal u b k p i F + subtotal u b k p i G ≤ subtotal u b k p i H := by
  simp only [subtotal,←sum_add_distrib]
  refine sum_le_sum fun d _ => sum_le_sum fun s _ => ?_
  exact joinMarks _ _ _ (fun t => ok d t s)

theorem joinBranch (u b n k : ℕ) (L : List Packed.Pair) {F G H : ℕ → ℕ → ℕ}
    (ok : ∀ e l, F e l + G e l ≤ H e l) :
    Packed.branch u b n k L F + Packed.branch u b n k L G ≤ Packed.branch u b n k L H := by
  simp only [Packed.branch,Packed.amount,Packed.bump,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  split
  · rw [←mul_add,←mul_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ok _ _))
  exact le_rfl

def JointSheet (F G H : Sheet) :=
  (∀ i w, F.kept i w+G.kept i w ≤ H.kept i w) ∧
  (∀ i k r, F.other i k r+G.other i k r ≤ H.other i k r)

variable {F G H : Sheet}

theorem joinLow (u b n : ℕ) (w : Window) (i : Bool) (cut : ℕ) (ok : JointSheet F G H) :
    Packed.low u b n w i false (detailTable F.kept) cut +
    Packed.low u b n w i false (detailTable G.kept) cut ≤
    Packed.low u b n w i false (detailTable H.kept) cut := by
  apply joinBranch
  intro e l
  split
  · exact joinTotal _ _ _ _ _ (fun _ _ _ => ok.1 _ _)
  exact le_rfl

theorem joinHigh (u b n k r : ℕ) (i : Bool) (cut : ℕ) (ok : JointSheet F G H) :
    Packed.high u b n k r i false (poolTable F.other) cut +
    Packed.high u b n k r i false (poolTable G.other) cut ≤
    Packed.high u b n k r i false (poolTable H.other) cut := by
  apply joinBranch
  intro e l
  split
  · exact le_rfl
  exact joinTotal _ _ _ _ _ (fun _ _ _ => ok.2 _ _ _)

theorem joinUp {x y z d : ℕ} (hd : 0<d) (h : x+y ≤ z) :
    Packed.upward x d + Packed.upward y d ≤ Packed.upward z d + 1 := by
  have hx : d*Packed.upward x d ≤ x+(d-1) := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hy : d*Packed.upward y d ≤ y+(d-1) := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hz := Packed.covered z d hd
  by_contra hn
  have a : Packed.upward z d + 2 ≤ Packed.upward x d + Packed.upward y d := by omega
  have u := Nat.mul_le_mul_left d a
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_two] at u
  omega

def addSheet (f g : Sheet) : Sheet :=
  ⟨fun i w => f.kept i w + g.kept i w,fun i k r => f.other i k r + g.other i k r⟩
def spare (f : Sheet) (x : ℕ) : Sheet :=
  ⟨fun i w => f.kept i w + x,fun i k r => f.other i k r + x⟩

theorem joinNext (u b n bits : ℕ) (A : Deck) (C : Switches) (hu : Width u) (ok : Agrees A n u b)
    {F G H : Sheet} (h : JointSheet F G H) :
    JointSheet (nextSheet u b n bits A C F) (nextSheet u b n bits A C G)
      (spare (nextSheet u b n bits A C H) 1) := by
  have hd := Packed.denPos hu b
  have hr := (limits b).1
  have pos : 0 < Packed.scale u b n 1 := by unfold Packed.scale denominator;positivity
  constructor
  · intro i w
    simp only [nextSheet,spare]
    apply joinUp pos
    rw [add_add_add_comm]
    apply Nat.add_le_add
    · simp only [←useFineEq hd ok bits w i false]
      exact joinLow u b n w i _ h
    simp only [←usePoolEq hd ok bits w.k (w.x+w.y+w.z) i false]
    exact joinHigh u b n _ _ i _ h
  intro i k r
  simp only [nextSheet,spare]
  apply joinUp pos
  simp only [←usePoolEq hd ok bits k r i false]
  exact joinHigh u b n _ _ i _ h
end
noncomputable section
open Contacts Paths Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Alias29.Radix



variable {ι : Type} [DecidableEq ι]
def combined (s : Finset ι) (F : ι → Sheet) : Sheet where
  kept := fun i w => ∑ j ∈ s, (F j).kept i w
  other := fun i k r => ∑ j ∈ s, (F j).other i k r

def Major (s : Finset ι) (F : ι → Sheet) (H : Sheet) :=
  (∀ i w, (∑ j ∈ s, (F j).kept i w) ≤ H.kept i w) ∧
  (∀ i k r, (∑ j ∈ s, (F j).other i k r) ≤ H.other i k r)

theorem majorSelf (s : Finset ι) (F : ι → Sheet) : Major s F (combined s F) :=
  ⟨fun _ _ => le_rfl,fun _ _ _ => le_rfl⟩

theorem majorBoost {s : Finset ι} {F : ι → Sheet} {H : Sheet} (h : Major s F H) :
    Major s (fun j => boosted (F j)) (boosted H) :=
  ⟨fun i w => h.1 i (Badges.boost w),h.2⟩

theorem majorStep (u b n bits : ℕ) (A : Deck) (C : Switches) (hu : Width u)
    (ok : Agrees A n u b) {s : Finset ι} {F : ι → Sheet} {H : Sheet} (h : Major s F H) :
    Major s (fun j => nextSheet u b n bits A C (F j)) (spare (nextSheet u b n bits A C H) s.card) := by
  induction s using Finset.induction_on generalizing H with
  | empty => simp [Major]
  | @insert a s ha ih =>
    have add : JointSheet (F a) (combined s F) H := by
      simpa only [Major,sum_insert ha,combined,JointSheet] using h
    have v := joinNext u b n bits A C hu ok add
    have y := ih (majorSelf s F)
    constructor
    · intro i w
      rw [sum_insert ha]
      have m := y.1 i w
      have t := v.1 i w
      simp only [spare,card_insert_of_notMem ha] at m t ⊢
      omega
    intro i k r
    rw [sum_insert ha]
    have m := y.2 i k r
    have t := v.2 i k r
    simp only [spare,card_insert_of_notMem ha] at m t ⊢
    omega
end
noncomputable section
open Contacts Paths Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Alias29.Radix



variable {ι : Type} [DecidableEq ι]

variable (u n : ℕ) (b : Fin 11) (bits : ℕ) (A : ℕ → Deck) (C : Switches)

def batchedRun (pad : ℕ) (S : Sheet) : ℕ → Sheet
  | 0 => S
  | d+1 =>
    let a := b.val-(d+1)
    spare (nextSheet u a n bits (A a) C (boosted (batchedRun pad S d))) pad

theorem runLe (hu : Width u) (ok : ∀ a, a < b.val → Agrees (A a) n u a)
    (s : Finset ι) (F : ι → Sheet) (d : ℕ) (hd : d≤b.val) :
    Major s (fun i => runSheet u n b bits A C (F i) d)
      (batchedRun u n b bits A C s.card (combined s F) d) := by
  induction d with
  | zero => exact majorSelf s F
  | succ d ih =>
    simp only [batchedRun,runSheet]
    exact majorStep u _ n bits _ C hu (ok _ (by omega)) (majorBoost (ih (by omega)))

def first (S : Sheet) := Packed.beginning u n (lift (boosted S)).detailed

theorem firstLe {s : Finset ι} {F : ι → Sheet} {H : Sheet} (h : Major s F H) :
    (∑ j ∈ s, first u n (F j)) ≤ first u n H := by
  unfold first Packed.beginning
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [←mul_sum,←mul_sum]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact (majorBoost h).1 false _

def collected (s : Finset ι) (F : ι → Sheet) :=
  first u n (batchedRun u n b bits A C s.card (combined s F) b.val)

theorem sumEntry (hu : Width u) (ok : ∀ a, a < b.val → Agrees (A a) n u a)
    (s : Finset ι) (F : ι → Sheet) :
    (∑ j ∈ s, entry u n b bits A C (F j)) ≤ collected u n b bits A C s F :=
  firstLe u n (runLe u n b bits A C hu ok s F b.val le_rfl)

theorem align (S : Sheet) (r : Fin 11) (hr : r.val ≤ b.val) (d : ℕ) (hd : d≤r.val) :
    runSheet u n b bits A C S (b.val-r.val+d) =
      runSheet u n r bits A C (runSheet u n b bits A C S (b.val-r.val)) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc]
    simp only [runSheet,ih (by omega)]
    rw [show b.val - (b.val-r.val+d+1) = r.val-(d+1) by omega]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
