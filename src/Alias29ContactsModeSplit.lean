import Alias29ContactsMode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Mode
open Finset Contacts Paths _root_.Short2755.Primary.RootGame.Alias29.Reentry.Frame
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {u b : ℕ}
  {X : Type} [DecidableEq X] {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ}

/-- Combine a tagged or untagged ordinary continuation and a fully untagged
    linear continuation into a single half-discounted row. -/
def merged (tag : ℕ → Bool) (V : ℕ → Reward) (G : Reward) (h : ℕ) : Reward :=
  fun i n flags => if h=0 then V 0 i n flags + G i n flags
    else 2 * rebate tag (V 1) i n flags + 2 * G i n flags

theorem merge (l : ℕ → H → List Atom) (tag : ℕ → Bool) (V : ℕ → Reward) (G : Reward) :
    combo b l tag V + Frame.combo b l false (fun _ => G) =
    Frame.combo b l true (merged tag V G) := by
  simp only [combo,Frame.combo,if_true,Bool.false_eq_true,if_false,activeBill,
    merged,one_ne_zero,mul_add,sum_add_distrib]
  have t (m : ℕ) (F : Reward) :
      (∑ x : Assignment b (l m), (mult b (l m) x:ℚ) *
        (2 * F (continuing b (l m) x) (population b (l m) x) (fun d => Paths.keep b (l m) d x))) =
        2 * activeBill b (l m) F := by
    rw [activeBill,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [t 2 (rebate tag (V 1)),t 2 G,t 0 (rebate tag (V 1)),t 0 G]
  unfold activeBill
  ring

abbrev BasePay := Reentry.Pay

def together (o : Overlay b g) (f : Frame g) (tag : ℕ → ℕ → Bool) (V : Pay) (G : BasePay) :=
  merged (tag f.active.card) (fees o f (tag f.active.card) V) (Reentry.fees o f G 0)

theorem rowMix (o : Overlay b g) (f : Frame g) (tag : ℕ → ℕ → Bool) (V : Pay) (G : BasePay) :
    rowBill u o f tag V + Reentry.rowBill u o f (fun _ => false) G =
    f.selection b u o * ((16*(radix b:ℚ))^Fintype.card f.Rest / 16^Fintype.card H) *
      Frame.combo b (f.atoms (starts u b)) true (together o f tag V G) := by
  rw [rowBill,Reentry.rowBill,←mul_add,together,←merge]
  rfl
theorem splitPhysical
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (o : Overlay b g) (detail : ℕ → ℕ → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : Pay) (hv : ∀ s h t n flags, 0 ≤ V s h t n flags)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      ∀ (a : H → Stage) (o' : Overlay (b+1) a),
      (∀ j, History p key w (T j) (b+1) (N j) (a j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) *
        V o'.count (hit true r) (moving r).card (outcome b r z) (vacant r))
    (l : (H → X) → (H → Fin (radix b)) → ℚ) (hl : ∀ x z, 0 ≤ l x z)
    (G : BasePay) (hg : ∀ s t n flags, 0 ≤ G s t n flags)
    (linear : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      ∀ (a : H → Stage) (o' : Overlay (b+1) a),
      (∀ j, History p key w (T j) (b+1) (N j) (a j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, l x z ≤ (∏ j, N j) *
        G o'.count (moving r).card (outcome b r z) (vacant r)) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, (f x z+l x z)) ≤
    (∏ j, M j) * ∑ a : Frame g,
      a.selection b u o * ((16*(radix b:ℚ))^Fintype.card a.Rest / 16^Fintype.card H) *
        Frame.combo b (a.atoms (starts u b)) true (together o a detail V G) := by
  have h := groupedPhysical hu hw hp hb old o detail f hf V hv next
  have k := Reentry.groupedPhysical hu hw hp hb old o (fun _ => false) l hl G hg linear
  simp only [sum_add_distrib]
  refine (add_le_add h k).trans (le_of_eq ?_)
  rw [←mul_add,←sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun a _ => rowMix ..)
#print axioms splitPhysical
#print axioms merge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Mode
