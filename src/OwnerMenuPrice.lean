import TreePriceLower
import Uniform2754Shortage

/-! Section 3.3. A price for the 2,752 signer's owner menus and tree.
The first t roots require just the prefixes specified by the two
all-match joins. Each distinct quarter and half costs eight calls.
The charged joins use independent uniform lists of matched residues.
This is a finite population calculation, before proving that the
machine generates the lists, charges and sample split. -/

namespace Uniform2752.TreeCost.Owner
open Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
open Sample (tiers tiers_mono)
open JoinPrice (bill Labels Fits)
set_option autoImplicit false

/-- Alternating extension, left first. After s reads, the child counts
are ⌈s/2⌉ and ⌊s/2⌋. A requested half needs two quarter lists of cap 5. -/
def menu (k t : ℕ) :=
  let u := fullReads k t
  8 * (u + fullReads 5 ((u+1)/2) + fullReads 5 (u/2))

theorem menu_eq (k t : ℕ) (p : Lists 1 k) (q r : Lists 1 5) :
    menu k t =
      let u := Pair.used (k+k) t p
      8 * (u + Pair.used 10 ((u+1)/2) q + Pair.used 10 (u/2) r) := by
  simp only [menu, used_one k t p, used_one 5]

private theorem reads_mono (k : ℕ) : Monotone (fullReads k) := by
  intro i j h
  exact card_le_card fun _ a => mem_filter.mpr
    ⟨(mem_filter.mp a).1, ((mem_filter.mp a).2).trans_le h⟩

theorem menu_mono (k : ℕ) : Monotone (menu k) := by
  intro i j h
  have w := reads_mono k h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add w
    (reads_mono 5 (Nat.div_le_div_right (Nat.add_le_add_right w 1))))
    (reads_mono 5 (Nat.div_le_div_right w)))

/-- One tape includes all the randomness below a position. The top
position of a subtree has width n. Its hash is charged by its parent. -/
structure Draw (n : ℕ) where
  Ω : Type
  finite : Fintype Ω
  levels : List (ℕ × ℕ)
  work : ℕ → Ω → ℕ
  mono : ∀ x, Monotone (fun t => work t x)

attribute [instance] Draw.finite

variable {n m d a b k : ℕ}

def base (k n : ℕ) : Draw n :=
  ⟨Unit, inferInstance, [(1,k), (1,5)], fun t _ => menu k t, fun _ => menu_mono k⟩

def Draw.pair (x : Draw n) (d m : ℕ) : Draw m where
  Ω := Labels d (n+n) × x.Ω × x.Ω
  finite := inferInstanceAs (Fintype (Labels d (n+n) × x.Ω × x.Ω))
  levels := (d,n) :: x.levels
  work := JoinPrice.calls (d := d) (N := n+n) x.work x.work
  mono := by
    intro p s t h
    have w : Pair.used (n+n) s p.1 ≤ Pair.used (n+n) t p.1 :=
      card_le_card fun _ e => mem_filter.mpr
        ⟨(mem_filter.mp e).1, ((mem_filter.mp e).2).trans_le h⟩
    exact Nat.add_le_add (Nat.add_le_add w
      (x.mono _ (Nat.div_le_div_right (Nat.add_le_add_right w 1))))
      (x.mono _ (Nat.div_le_div_right w))

def Draw.Upper (x : Draw n) (A : ℕ → ℕ) := Fits rate x.work n A

variable {x : Draw n} {A : ℕ → ℕ}

theorem Draw.Upper.tier (h : x.Upper A) (mono : Monotone A)
    (lo : A k ≤ a) (hi : A n ≤ b) : x.Upper (tiers k a b) := by
  intro i he
  refine (h i he).trans (pow_le_pow_right₀ rate_bounds.1 ?_)
  unfold tiers
  split
  · exact (mono ‹_›).trans lo
  · exact (mono he).trans hi

theorem base_tier {j : ℕ} (lo : menu j k ≤ a) (hi : menu j n ≤ b) :
    (base j n).Upper (tiers k a b) := by
  have h : (base j n).Upper (menu j) := by
    intro i _
    change 𝔼 _ : Unit, rate ^ menu j i ≤ _
    rw [Fintype.expect_const]
  exact h.tier (menu_mono _) lo hi

theorem Draw.Upper.step {u v w : ℕ} (h : x.Upper (tiers k a b))
    (hd : 1 < d) (ord : a ≤ b)
    (small : n+n+b+b < 300000)
    (lo : JoinPrice.price d (n+n) (bill (tiers k a b) (tiers k a b)) u ≤ v)
    (hi : JoinPrice.price d (n+n) (bill (tiers k a b) (tiers k a b)) m ≤ w) :
    (x.pair d m).Upper (tiers u v w) := by
  let B := tiers k a b
  have hm : Monotone B := tiers_mono ord
  have room : bill B B (n+n) - bill B B 0 < 300000 := by
    unfold bill B tiers
    split_ifs <;> omega
  have fit : (x.pair d m).Upper (JoinPrice.price d (n+n) (bill B B)) := by
    intro i _
    exact JoinPrice.compose hd rate_bounds.1 rate_bounds.2 hm hm
      (fun t ht => h t (by omega)) (fun t ht => h t (by omega)) room i
  exact fit.tier (JoinPrice.price_mono hd _ _) lo hi

/-- Uniformly charge all reads at the root. -/
theorem Draw.Upper.cap (h : x.Upper (tiers k a b)) (hd : 1 < d) (ord : a ≤ b) (m : ℕ) :
    (x.pair d m).Upper (tiers 0 (n+n+b+b) (n+n+b+b)) := by
  have : NeZero d := ⟨by omega⟩
  have f : x.Upper (fun _ => b) := by
    intro t ht
    refine (h t ht).trans (pow_le_pow_right₀ rate_bounds.1 ?_)
    change tiers k a b t ≤ b
    unfold tiers
    split <;> omega
  intro i _
  refine (JoinPrice.separate (d := d) (N := n+n) rate_bounds.1
    (fun t ht => f t (by omega)) (fun t ht => f t (by omega)) i).trans ?_
  simp only [tiers, ite_self]
  rw [← Fintype.expect_const (ι := Labels d (n+n)) (rate ^ (n+n+b+b))]
  refine ex_le_ex fun _ => pow_le_pow_right₀ rate_bounds.1 ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right
    ((card_filter_le _ _).trans_eq (card_range _)) _) _

def low16 := (base 25 616).pair 256 1183
def low32 := ((base 17 274).pair 256 162).pair 16 1183
def low64 := (((base 15 211).pair 256 77).pair 16 162).pair 16 1183
def top (x : Draw 1183) := ((x.pair 512 2319).pair 512 9667).pair 128 722181

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem tier16 : low16.Upper (tiers 1139 2199 2220) := by
  have h : (base 25 616).Upper (tiers 576 544 560) :=
    base_tier (by decide +kernel) (by decide +kernel)
  exact h.step (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem tier32 : low32.Upper (tiers 1139 2597 2606) := by
  have h : (base 17 274).Upper (tiers 213 368 416) :=
    base_tier (by decide +kernel) (by decide +kernel)
  have g : ((base 17 274).pair 256 162).Upper (tiers 144 1158 1206) :=
    h.step (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact g.step (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem tier64 : low64.Upper (tiers 1139 4150 4158) := by
  have h : (base 15 211).Upper (tiers 147 320 368) :=
    base_tier (by decide +kernel) (by decide +kernel)
  have g : ((base 15 211).pair 256 77).Upper (tiers 54 908 996) :=
    h.step (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have f : (((base 15 211).pair 256 77).pair 16 162).Upper (tiers 144 1935 1969) :=
    g.step (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact f.step (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- Match every modulus and width of the three public owner shapes,
including the two all-match levels (zero matched bits). -/
theorem profiles :
    (top low16).levels = (Uniform2754.Shortage.profile 16).map (fun p => (2 ^ p.1,p.2)) ∧
    (top low32).levels = (Uniform2754.Shortage.profile 32).map (fun p => (2 ^ p.1,p.2)) ∧
    (top low64).levels = (Uniform2754.Shortage.profile 64).map (fun p => (2 ^ p.1,p.2)) := by
  decide +kernel

#print axioms menu_eq
#print axioms profiles
end Uniform2752.TreeCost.Owner
