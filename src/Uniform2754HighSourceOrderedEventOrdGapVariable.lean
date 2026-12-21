import Uniform2754HighSourceOrderedEventOrdGapGram
import Uniform2754HighSourceOrderedEventOrdGapChoices

/-! The product of local prices bounds a free stretch with arbitrary
site-dependent transfers, including a stretch of length one. -/
namespace Uniform2754.GapTransfer.Link
noncomputable section

def path (y : Pair) : List Link → Pair
  | [] => y
  | e::es => e.act (path y es)

def priceProd : List Link → ℝ
  | [] => 1
  | e::es => e.price * priceProd es

def checks (y : Pair) : List Link → ℝ → Prop
  | [], p => sq y ≤ p
  | e::es, p => e.valid p ∧ checks y es e.price

variable {x y : Pair} {es : List Link} {p : ℝ}

theorem length_bound (h : checks y es p) :
    sq (path y es) ≤ p * priceProd es ^ 2 ∧ 0 ≤ priceProd es := by
  induction es generalizing p with
  | nil =>
    rw [checks] at h
    simpa [path,priceProd] using h
  | cons e es ih =>
    rw [checks] at h
    obtain ⟨ha,hb⟩ := ih h.2
    have hp : 0 ≤ p*e.price := by
      obtain ⟨_,m,hm,ht,_⟩ := h.1
      refine le_trans ?_ hm
      unfold trace at ht
      nlinarith only [ht,sq_nonneg e.a,sq_nonneg e.b,sq_nonneg e.c,sq_nonneg e.d]
    rw [path,priceProd]
    refine ⟨(e.gram p h.1 _).trans ?_,mul_nonneg h.1.1 hb⟩
    exact (mul_le_mul_of_nonneg_left ha hp).trans_eq (by ring)

theorem transfer (h : checks y es p) (hx : sq x ≤ p) :
    dot x (path y es) ≤ p * priceProd es := by
  obtain ⟨ha,hb⟩ := length_bound h
  have hd := mul_le_mul_of_nonneg_left hx (sq_nonneg (priceProd es))
  generalize priceProd es = r at *
  generalize path y es = z at *
  simp only [sq,dot] at ha hd ⊢
  rcases hb.eq_or_lt with hr | hr
  · subst r
    have hz : z.1 = 0 ∧ z.2 = 0 := by
      constructor <;> nlinarith only [ha,sq_nonneg z.1,sq_nonneg z.2]
    simp [hz]
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [ha,hd,sq_nonneg (r*x.1-z.1),sq_nonneg (r*x.2-z.2)]

def entry (e : Link) (a b : Bool) :=
  if a then (if b then e.d else e.c) else (if b then e.b else e.a)

def suffix (y : Pair) : List Link → Bool → List Bool → ℝ
  | [], a, _ => atBit y a
  | _::_, _, [] => 0
  | e::es, a, b::xs => e.entry a b * suffix y es b xs

def weight (x y : Pair) (es : List Link) : List Bool → ℝ
  | [] => 0
  | a::xs => atBit x a * suffix y es a xs

theorem expansion (y : Pair) (es : List Link) (a : Bool) :
    total es.length (suffix y es a) = atBit (path y es) a := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons,total]
    simp only [suffix,total_mul,ih,path]
    cases a <;> rfl

theorem variable_bound (h : checks y es p) (hx : sq x ≤ p) :
    total (es.length+1) (weight x y es) ≤ p * priceProd es := by
  rw [total]
  simp only [weight,total_mul,expansion]
  exact transfer h hx

#print axioms variable_bound
end
end Uniform2754.GapTransfer.Link
