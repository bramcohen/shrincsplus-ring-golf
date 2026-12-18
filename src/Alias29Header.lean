import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.IntervalCases
namespace Alias29.Header
open Finset
set_option maxHeartbeats 600000

/-- Relative time zero is the first child of the chosen owner.
A stream can be any superset satisfying these upper envelope rules. -/
structure Stream (q : ℕ) where
  z : ℕ
  V : ℕ → Finset ℕ
  S : ℕ → Finset ℕ
  K : ℕ → Finset ℕ
  root : z % 2049 ∈ K 0
  free : z % 2049 ∉ V 0
  next : ∀ j < 45, ∀ x ∈ K j, ∀ b : ℕ, b < 2 →
    (2*x+b)%2049 ∈ K (j+1) ∪ S (j+1)
  parent : ∀ j < 45, ∀ y ∈ V (j+1) ∪ S (j+1),
    ∃ x ∈ V j, ∃ b : ℕ, b < 2 ∧ (2*x+b)%2049 = y
  reduced : ∀ j, ∀ x ∈ V j, x < 2049
  send : ∀ j, (S j).card ≤ q
  final : (K 45).card ≤ q

variable {q : ℕ} (s : Stream q)
def site (j y : ℕ) := (2^j*s.z+y)%2049
def key (j c : ℕ) := (2^j*s.z+1024+c)%2049
def cut (j y : ℕ) : Prop :=
  if j < 11 then key s j ((y+1)/2) ∈ s.V j else site s (j+1) y ∈ s.S (j+1)
instance (j y : ℕ) : Decidable (cut s j y) := by unfold cut; split <;> infer_instance

def children (L : Finset ℕ) := (L ×ˢ range 2).image (fun p => 2*p.1+p.2)
theorem children_mem {L : Finset ℕ} {y : ℕ} : y ∈ children L ↔ y/2 ∈ L := by
  simp only [children, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨⟨x,b⟩,⟨h,hb⟩,rfl⟩
    change (2*x+b)/2 ∈ L
    rw [show (2*x+b)/2 = x by omega]
    exact h
  · intro h
    exact ⟨(y/2,y%2), ⟨h,by dsimp; omega⟩,by dsimp; omega⟩

theorem children_card (L : Finset ℕ) : (children L).card = 2*L.card := by
  unfold children
  rw [card_image_of_injOn, card_product, card_range, Nat.mul_comm]
  rintro ⟨x,b⟩ h ⟨y,c⟩ k e
  simp only [mem_coe, mem_product, mem_range] at h k
  dsimp at e
  exact Prod.ext (show x = y by omega) (show b = c by omega)

def alive : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => (children (alive j)).filter (fun y => ¬cut s j y)

theorem step {j y : ℕ} :
    y ∈ alive s (j+1) ↔ y/2 ∈ alive s j ∧ ¬cut s j y := by
  rw [alive, mem_filter, children_mem]

theorem size {j y : ℕ} (h : y ∈ alive s j) : y < 2^j := by
  induction j generalizing y with
  | zero => simp [alive] at h; omega
  | succ j ih =>
    have := ih ((step s).mp h).1
    rw [Nat.pow_succ]
    omega

theorem site_step (j y : ℕ) :
    site s (j+1) y = (2*site s j (y/2)+y%2)%2049 := by
  unfold site
  rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
  omega

private theorem same_double {x y : ℕ} (e : (2*x)%2049 = (2*y)%2049) :
    x%2049 = y%2049 := by
  have f (a : ℕ) : (1025*(2*a))%2049 = a%2049 := by
    rw [show 1025*(2*a) = a + a*2049 by omega, Nat.add_mul_mod_self_right]
  rw [← f x, ← f y, Nat.mul_mod, e, ← Nat.mul_mod]

theorem no_alt {j y : ℕ} (hj : j < 11) (hu : site s j (y/2) ∉ s.V j)
    (hc : ¬cut s j y) : site s (j+1) y ∉ s.V (j+1) ∪ s.S (j+1) := by
  unfold cut at hc
  rw [if_pos hj] at hc
  intro h
  obtain ⟨x,hx,b,hb,e⟩ := s.parent j (by omega) _ h
  rw [site_step] at e
  have h0 := s.reduced j x hx
  have hv : x ≠ site s j (y/2) := fun he => hu (he ▸ hx)
  apply hc
  have hb' : b ≠ y%2 := by
    intro h
    subst b
    have u := same_double (x:=x) (y:=site s j (y/2)) (Nat.ModEq.add_right_cancel' (y%2) e)
    rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt (show site s j (y/2) < 2049 from Nat.mod_lt _ (by decide))] at u
    exact hv u
  have eq1 : (2*key s j ((y+1)/2)+b)%2049 = (2*site s j (y/2)+y%2)%2049 := by
    unfold key site
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
        Nat.add_mod _ (y%2), Nat.mul_mod 2 ((2^j*s.z+y/2)%2049), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [show 2*(2^j*s.z+1024+(y+1)/2)+b = 2*(2^j*s.z+y/2)+y%2+2049 by omega,
      Nat.add_mod_right]
  have u := same_double (x:=x) (y:=key s j ((y+1)/2)) (Nat.ModEq.add_right_cancel' b (e.trans eq1.symm))
  rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt (show key s j ((y+1)/2) < 2049 from Nat.mod_lt _ (by decide))] at u
  exact u ▸ hx

theorem valid {j y : ℕ} (hj : j ≤ 45) (h : y ∈ alive s j) :
    site s j y ∈ s.K j ∧ (j ≤ 11 → site s j y ∉ s.V j) := by
  induction j generalizing y with
  | zero =>
    simp only [alive, mem_singleton] at h
    subst y
    simpa [site] using And.intro s.root s.free
  | succ j ih =>
    obtain ⟨h1,h2⟩ := (step s).mp h
    obtain ⟨h3,h4⟩ := ih (by omega) h1
    have hn := s.next j (by omega) _ h3 (y%2) (by omega)
    rw [← site_step] at hn
    by_cases he : j < 11
    · have hn' := no_alt s he (h4 (by omega)) h2
      rw [mem_union] at hn hn'
      exact ⟨hn.resolve_right (fun m => hn' (.inr m)), fun _ m => hn' (.inl m)⟩
    · unfold cut at h2
      rw [if_neg he] at h2
      exact ⟨(mem_union.mp hn).resolve_right h2, fun h => by omega⟩

theorem ancestor {j n y : ℕ} (h : y ∈ alive s (j+n)) :
    y / 2^n ∈ alive s j := by
  induction n generalizing y with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    exact ih ((step s).mp h).1

def lost (j : ℕ) := children (alive s j) \ alive s (j+1)
theorem split_level (j : ℕ) :
    (alive s (j+1)).card + (lost s j).card = 2*(alive s j).card := by
  have sub : alive s (j+1) ⊆ children (alive s j) :=
    fun _ h => children_mem.mpr ((step s).mp h).1
  rw [lost, card_sdiff_of_subset sub, ← children_card]
  exact Nat.add_sub_of_le (card_le_card sub)

theorem distinct (j : ℕ) {x y : ℕ} (h : x/2048 = y/2048)
    (e : site s j x = site s j y) : x = y := by
  unfold site at e
  omega

theorem groups {j : ℕ} {F D : Finset ℕ}
    (a : ∀ y ∈ F, y/2048 ∈ alive s j)
    (d : ∀ y ∈ F, site s (j+11) y ∈ D)
    (b : D.card ≤ q) : F.card ≤ (alive s j).card*q := by
  refine le_trans (b := (alive s j ×ˢ D).card) ?_ ?_
  · apply card_le_card_of_injOn (fun y => (y/2048,site s (j+11) y))
    · exact fun y h => mem_product.mpr ⟨a y h,d y h⟩
    · exact fun _ _ _ _ e => distinct s _ (congrArg Prod.fst e) (congrArg Prod.snd e)
  · rw [card_product]
    exact Nat.mul_le_mul_left _ b

theorem late (j : ℕ) (hj : 1 ≤ j) :
    (lost s (j+10)).card ≤ (alive s j).card*q := by
  refine groups s (D:=s.S (j+11)) ?_ ?_ (s.send _)
  · intro y h
    have h0 := children_mem.mp (mem_sdiff.mp h).1
    have hh := ancestor s (j:=j) (n:=10) h0
    rw [Nat.div_div_eq_div_mul] at hh
    exact hh
  · intro y h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    have hc : cut s (j+10) y := by
      by_contra hn
      exact b ((step s).mpr ⟨children_mem.mp a,hn⟩)
    unfold cut at hc
    rw [if_neg (by omega)] at hc
    exact hc

attribute [local irreducible] alive
theorem terminal : (alive s 45).card ≤ (alive s 34).card*q := by
  refine groups s (D:=s.K 45) ?_ ?_ s.final
  · intro y h; exact ancestor s (j:=34) (n:=11) (y:=y) h
  · exact fun _ h => (valid s (j:=45) (by decide) h).1

end Alias29.Header
