import Uniform2754ChainLateProofSatComparison
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000


variable {ι : Type} {u b n k : ℕ} {A : Deck} {s : Finset ι}

theorem sumPacked (ok : Agrees A 28 u b) {a l : ℕ} (ha : k+a+l ≤ 28)
    (i : Bool) (F : ι → Gain) (G : Gain)
    (h : ∀ o t x, x ≤ k+(a+l) → (∑ j ∈ s, F j o t x) ≤ G o t x) :
    (∑ j ∈ s, applyPacked A 0 28 k (a+l) i (F j) a) ≤
      applyPacked A 0 28 k (a+l) i G a := by
  simp only [byPacket ok 0 k a l i _ ha,applyRow]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [sum_comm]
  apply sum_le_sum
  intro o _
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ (h o t.val x (by have := mem_range.mp hx; omega))

theorem poolBound (hu : Width u) (hb : b < 11) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    {r : ℕ} (hr : k+r ≤ n) (i : Bool) (c : ℕ) (F : ι → Sheet) (Q : Page)
    (h : ∀ o x y, x+y ≤ n → (∑ j ∈ s, (F j).other o x y) ≤ Q.pool o x) :
    (∑ j ∈ s, Packed.high u b n k r i false (poolTable (F j).other) c) ≤
      high u b n A Q i k c := by
  have hd := Packed.denPos hu b
  have len (z : ℕ) (hz : k+z ≤ n) := coarseSize u b k z n hz
  have l := len r hr
  have t := len (n-k) (by omega)
  rw [←Packed.poolEq u b n k r hd,List.length_map] at l
  rw [←Packed.poolEq u b n k (n-k) hd,List.length_map] at t
  simp only [Larger.fallbackEq hd ok hn 0 k r i false _ c hr]
  unfold high
  rw [←Larger.poolRowsEq]
  unfold Larger.fallback
  have below := poolLe (k:=k) (n:=n) (r:=r) hu hb (by omega)
  rw [←Packed.poolEq u b n k r hd,←Packed.poolEq u b n k (n-k) hd] at below
  refine le_trans ?_ (branchBelow hu (by omega) (by omega) below _)
  apply sumBranch hu (by omega)
  intro a d had
  by_cases hcut : a+d<c
  · simp [hcut]
  simp only [if_neg hcut]
  apply sumPacked ok (by omega)
  intro o t x hx
  exact h o _ _ (by omega)

theorem boostMove {w : Window} (hw : Badges.boost w = w) (n j x a : ℕ) :
    Badges.boost (move w n j x a) = move w n j x (Badges.raise a) := by
  have ex := congrArg Window.tx hw
  have ey := congrArg Window.ty hw
  change Badges.raise w.tx = w.tx at ex
  change Badges.raise w.ty = w.ty at ey
  unfold Badges.boost move
  simp only [ex]
  split <;> simp only [ey, show Badges.raise 0 = 0 by rfl]

def price (b : ℕ) (Q : Page) (i : Bool) (age : ℕ) (v : Window) :=
  if b ≠ 0 ∧ 10 < v.k then Q.pool i v.k else Q.fine i age v

def FineBound (n b : ℕ) (s : Finset ι) (F : ι → Sheet) (Q : Page) :=
  ∀ i age w v, Badges.boost w = w → WindowCovers n age w v →
    (∑ j ∈ s, (F j).kept i w) ≤ price b Q i age v

theorem nextBound {F : ι → Sheet} {Q : Page} (h : FineBound n (b+1) s F Q)
    {age : ℕ} {w v : Window} (hw : Badges.boost w = w) (hv : WindowCovers n age w v)
    (j : ℕ) (o : Bool) (a x : ℕ) (hx : x ≤ j) (hj : j+v.x ≤ n) :
    (∑ t ∈ s, (boosted (F t)).kept o (move w n j x a)) ≤ next n b Q age v j o a x := by
  have e := hv.step b j a x hx hj
  have eq := boostMove hw n j x a
  have stable : Badges.boost (move w n j x (Badges.raise a)) = move w n j x (Badges.raise a) := by
    rw [←eq,Badges.twice]
  simp only [boosted,eq]
  have z := h o _ _ _ stable e
  unfold price at z
  rw [←e.center] at z
  simpa only [next,Nat.succ_ne_zero,ne_eq,not_false_eq_true,true_and,move] using z

theorem lowBound (hu : Width u) (hb : b < 11) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    {F : ι → Sheet} {Q : Page} (h : FineBound n (b+1) s F Q)
    {age : ℕ} {w v : Window} (hw : Badges.boost w = w) (hv : WindowCovers n age w v)
    (i : Bool) :
    (∑ t ∈ s, Packed.low u b n w i false (detailTable (boosted (F t)).kept) (cut b n w.k)) ≤
      low u b n A Q i age v := by
  have hd := Packed.denPos hu b
  have l := fineSize u b n w hv.concrete
  rw [←Packed.detailEq u b n w hd,List.length_map] at l
  have t := rateLen u b hv
  have below := gridLe hu hb hv
  rw [←Packed.detailEq u b n w hd] at below
  have z := hv.concrete
  have ex := hv.recent
  simp only [Larger.retainedEq hd ok hn 0 w i false _ _ hv.concrete]
  unfold low
  rw [←leftCut]
  unfold Larger.retained
  rw [←hv.center]
  refine le_trans ?_ (branchBelow hu (by omega) (by omega) below _)
  apply sumBranch hu (by omega)
  intro a d had
  by_cases hcut : a+d < cut b n w.k
  · simp only [if_pos hcut]
    apply sumPacked ok (by omega)
    intro o tag x hx
    exact nextBound h hw hv _ _ _ _ hx (by omega)
  simp [hcut]

#print axioms poolBound
#print axioms lowBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def dates (b : ℕ) := (univ : Finset (Fin 44)).filter fun p => 32 ≤ p.val ∧ 4*b ≤ p.val

def stamp (b : ℕ) (c : Fin 4) : Fin 44 := ⟨(4*b+c.val)%44,by omega⟩
def block (p : Fin 44) : Fin 11 := ⟨p.val/4,by omega⟩
def digit (p : Fin 44) : Fin 4 := ⟨p.val%4,by omega⟩

theorem stampVal {b : ℕ} (hb : b ≤ 10) (c : Fin 4) : (stamp b c).val = 4*b+c.val :=
  Nat.mod_eq_of_lt (by omega)

theorem datesSum {b : ℕ} (hb : b ≤ 10) (f : Fin 44 → ℕ) :
    (∑ p ∈ dates b, f p) =
      (if 8 ≤ b then ∑ c : Fin 4, f (stamp b c) else 0) +
      ∑ p ∈ dates (b+1), f p := by
  rw [←sum_filter_add_sum_filter_not (dates b) (fun p => p.val < 4*(b+1)) f]
  congr 1
  · split
    · rename_i lo
      symm
      apply sum_bij (fun c _ => stamp b c)
      · intro c _
        simp only [dates,mem_filter,mem_univ,true_and,stampVal hb]
        omega
      · intro c _ d _ he
        have e := congrArg Fin.val he
        simp only [stampVal hb] at e
        exact Fin.ext (by omega)
      · intro p hp
        simp only [dates,mem_filter] at hp
        refine ⟨digit p,mem_univ _,Fin.ext ?_⟩
        rw [stampVal hb]
        simp only [digit]
        omega
      exact fun _ _ => rfl
    apply sum_eq_zero
    intro p hp
    simp only [dates,mem_filter] at hp
    omega
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [dates,mem_filter,mem_univ,true_and]
  omega

theorem card_le (b : ℕ) : (dates b).card ≤ 12 := by
  have x : dates b ⊆ dates 0 := by
    intro p hp
    simp only [dates,mem_filter] at hp ⊢
    exact ⟨hp.1,hp.2.1,by omega⟩
  exact (card_le_card x).trans (by decide +kernel)

theorem past : dates 11 = ∅ := by
  ext p
  simp only [dates,mem_filter,notMem_empty,iff_false]
  omega

theorem scalePos {u : ℕ} (hu : Width u) (b n : ℕ) : 0 < Packed.scale u b n 1 := by
  have h := (limits b).1
  have d := Packed.denPos hu b
  unfold Packed.scale denominator
  positivity

theorem sumUp {d v b : ℕ} (hd : 0 < d) (f : Fin 44 → ℕ)
    (le : (∑ p ∈ dates b, f p) ≤ v) :
    (∑ p ∈ dates b, Packed.upward (f p) d) ≤ Packed.upward v d + 12 := by
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [mul_sum,mul_add]
  have h (p : Fin 44) (_ : p ∈ dates b) :
      d * Packed.upward (f p) d ≤ f p + d := by
    have t : d * Packed.upward (f p) d ≤ f p + (d-1) := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    omega
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm (dates b).card]
  exact Nat.add_le_add (le.trans (Packed.covered v d hd)) (Nat.mul_le_mul_left _ (card_le b))

theorem rounded (n v : ℕ) : v ≤ roundUp n v :=
  Packed.covered _ _ (by unfold unitSize; positivity)

#print axioms datesSum
#print axioms sumUp
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000


def cuts (n : ℕ) : Switches := fun b _ w => cut b n w.k

def book (u n : ℕ) (D : ℕ → Deck) (S : ℕ → Fin 4 → Sheet) (b : ℕ) (p : Fin 44) :=
  runSheet u n (block p) 0 D (cuts n) (menu n (S (block p).val (digit p))) ((block p).val-b)

variable {u n b : ℕ} {D : ℕ → Deck} {S : ℕ → Fin 4 → Sheet}

theorem endBook (u n : ℕ) (D : ℕ → Deck) (S : ℕ → Fin 4 → Sheet)
    (hb : b ≤ 10) (c : Fin 4) :
    book u n D S b (stamp b c) = menu n (S b c) := by
  have z : (block (stamp b c)).val = b := by simp only [block,stampVal hb]; omega
  have e : digit (stamp b c) = c := by
    apply Fin.ext
    simp only [digit,stampVal hb]
    omega
  unfold book
  rw [z,e,Nat.sub_self,runSheet]

theorem nextBook (u n : ℕ) (D : ℕ → Deck) (S : ℕ → Fin 4 → Sheet)
    (p : Fin 44) (hp : p ∈ dates (b+1)) :
    book u n D S b p =
      nextSheet u b n 0 (D b) (cuts n) (boosted (book u n D S (b+1) p)) := by
  have a : b < (block p).val := by simp only [dates,mem_filter,block] at hp ⊢; omega
  unfold book
  rw [show (block p).val-b=(block p).val-(b+1)+1 by omega,runSheet,
    show (block p).val-((block p).val-(b+1)+1)=b by omega]

theorem keptStep (hu : Width u) (ok : Agrees (D b) n u b) (i : Bool) (w : Window)
    (p : Fin 44) (hp : p ∈ dates (b+1)) :
    (book u n D S b p).kept i w =
    Packed.upward
      (Packed.low u b n w i false (detailTable (boosted (book u n D S (b+1) p)).kept) (cut b n w.k) +
       Packed.high u b n w.k (w.x+w.y+w.z) i false (poolTable (book u n D S (b+1) p).other)
        (cut b n w.k)) (Packed.scale u b n 1) := by
  rw [nextBook u n D S p hp, useFineEq (Packed.denPos hu b) ok 0,
    usePoolEq (Packed.denPos hu b) ok 0]
  rfl

theorem poolStep (hu : Width u) (ok : Agrees (D b) n u b) (i : Bool) (k r : ℕ)
    (p : Fin 44) (hp : p ∈ dates (b+1)) :
    (book u n D S b p).other i k r =
    Packed.upward (Packed.high u b n k r i false (poolTable (book u n D S (b+1) p).other) 0)
      (Packed.scale u b n 1) := by
  rw [nextBook u n D S p hp, usePoolEq (Packed.denPos hu b) ok 0]
  rfl

#print axioms keptStep
#print axioms poolStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
