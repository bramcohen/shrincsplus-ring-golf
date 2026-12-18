import Uniform2754HighSourcePatterns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

structure Pattern where
  route : List Cover.Tile
  order : List ℕ
  degree : ℕ
  bits : ℕ
  deriving DecidableEq

variable {n : ℕ}
def code (xs : List (Cover.Mark (Fin n))) : Pattern :=
  ⟨xs.map Cover.forget,links xs,(owners xs).card,extraBits xs⟩

variable (k : Fin 3) (x : Ticket) {i h : ℕ}

def fitsPattern (i : ℕ) (s : Finset (List (Cover.Mark (Fin n)))) (A : Bucket n → Prop)
    (u : Pattern) (b : Bucket n) :=
  A b ∧ ∃ xs ∈ s, code xs=u ∧ shape k (Event.path k x) i xs b

theorem patternPrice (i : ℕ) (s : Finset (List (Cover.Mark (Fin n)))) (A : Bucket n → Prop)
    (u : Pattern) (rate : Fin n → ℚ) (mass : ℚ) (pos : ∀ a, 0≤rate a) (nn : 0 ≤ mass)
    (each : ∀ xs ∈ s, code xs=u →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        mass * (∏ a ∈ owners xs, rate a) * returnPrice xs) :
    probability (fitsPattern k x i s A u) ≤
      mass * (1/2:ℚ)^u.bits * orderedCost univ rate u.degree := by
  let B := fun S (σ : Equiv.Perm (Fin u.degree)) (b : Bucket n) =>
    A b ∧ ∃ xs ∈ s, code xs=u ∧ owners xs=S ∧ keys S σ=names xs ∧ shape k (Event.path k x) i xs b
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨a,xs,m,q,d⟩
    have t : (owners xs).card=u.degree := congrArg Pattern.degree q
    obtain ⟨σ,w⟩ := nameKeys xs t
    exact ⟨_,mem_powersetCard.mpr ⟨subset_univ _,t⟩,σ,a,xs,m,q,rfl,w,d⟩
  intro S _ σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨_,_,xs,m,q,r,v,_⟩ := t
    have w := each xs m q
    have bits : extraBits xs=u.bits := congrArg Pattern.bits q
    rw [r,bitsPrice,bits,mul_right_comm] at w
    refine le_trans ?_ w
    apply probMono
    rintro b ⟨a,ys,_,q',_,v',hit⟩
    have same := q.trans q'.symm
    have eq : xs=ys := recover (congrArg Pattern.route same) (congrArg Pattern.order same)
      (v.symm.trans v')
    rw [eq]
    exact ⟨a,hit⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg (mul_nonneg nn (by positivity)) (prod_nonneg (fun a _ => pos a))

theorem patternMenu (hh : h≤11) (i : ℕ) (A : Bucket n → Prop)
    (rate : Pattern → Fin n → ℚ) (mass : Pattern → ℚ)
    (pos : ∀ u a, 0≤rate u a) (nn : ∀ u, 0 ≤ mass u)
    (each : ∀ xs ∈ menu k n i h hh x,
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        mass (code xs) * (∏ a ∈ owners xs, rate (code xs) a) * returnPrice xs) :
    probability (fun b => whole i h k n b x ∧ A b) ≤
      ∑ u ∈ (menu k n i h hh x).image code,
        mass u * (1/2:ℚ)^u.bits * orderedCost univ (rate u) u.degree := by
  apply bucketUnion _ _ (fitsPattern k x i (menu k n i h hh x) A)
  · intro b e
    obtain ⟨xs,m,z⟩ := inMenu k n i h hh x b e.1
    exact ⟨_,mem_image_of_mem _ m,e.2,xs,m,rfl,z⟩
  intro u _
  apply patternPrice k x _ _ _ _ _ _ (pos u) (nn u)
  rintro xs m rfl
  exact each xs m
#print axioms patternMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
