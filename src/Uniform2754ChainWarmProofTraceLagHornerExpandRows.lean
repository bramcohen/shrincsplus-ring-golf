import Uniform2754ChainWarmProofTraceLagHornerExpand
namespace WarmCore.Intake.Light.Lag.Horner
open Polynomial Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
variable {R : Type} [CommSemiring R] {A : Type}

noncomputable def term (a b u v : R) (i : ℕ) :=
  (C a + C b*splitFactor v 4) * splitFactor u 2 ^ i

noncomputable def ribbon (F G : ℕ → A → R) (u v : R) (n : ℕ) : List A → R[X]
  | [] => 0
  | r::tail =>
    ribbon F G u v (n-1) tail * splitFactor u 2 +
      (C (F n r) + C (G n r)*splitFactor v 4)

theorem ribbon_step (F G : ℕ → A → R) (u v : R) (n : ℕ) (r : A) (tail : List A) (t : ℕ) :
    (ribbon F G u v n (r::tail)).coeff t =
      (ribbon F G u v (n-1) tail).coeff t*u +
        2*(if t=0 then 0 else (ribbon F G u v (n-1) tail).coeff (t-1)) +
        if t=0 then F n r+G n r*v else if t=1 then 4*G n r else 0 := by
  rw [ribbon,coeff_add,advance,coeff_add,advance]
  cases t with
  | zero => simp
  | succ i =>
    cases i with
    | zero => simp
    | succ j => simp

theorem ribbon_expand (F G : ℕ → A → R) (u v : R) (n : ℕ) (D : List A) :
    ribbon F G u v n D =
      ∑ i : Fin D.length, term (F (n-i.val) D[i.val]) (G (n-i.val) D[i.val]) u v i.val := by
  induction D generalizing n with
  | nil => simp [ribbon]
  | cons a D ih =>
    change _ = ∑ i : Fin (D.length+1),
      term (F (n-i.val) (a::D)[i.val]) (G (n-i.val) (a::D)[i.val]) u v i.val
    rw [ribbon,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,
      Nat.sub_zero,term,pow_zero,mul_one,Finset.sum_mul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show n-(i.val+1)=n-1-i.val by omega,pow_succ,mul_assoc]

def gleft (q L : ℕ) (rich : Bool) (x : R) (n : ℕ) (r : ℕ × ℕ) :=
  baseSum q L rich n r.1 x (n+1)
def gright (q L : ℕ) (rich : Bool) (x : R) (n : ℕ) (r : ℕ × ℕ) :=
  baseSum q L rich (n-1) r.2 x n

theorem gsum_ribbon (q L : ℕ) (rich : Bool) (n t : ℕ) (x : R) (D : Lines) :
    gsum q L rich n t x D =
      (ribbon (gleft q L rich x) (gright q L rich x) (gkeep q L 2 x) (gkeep q L 4 x) n D).coeff t := by
  induction D generalizing n t with
  | nil => simp [gsum,ribbon]
  | cons a D ih =>
    rw [gsum,ribbon_step]
    simp only [gleft,gright,gstep,ih]

def hleft (q L : ℕ) (rich : Bool) (t : ℕ) (x : R) (n : ℕ) (r : Lines × Lines) :=
  gsum q L rich n t x r.1
def hright (q L : ℕ) (rich : Bool) (t : ℕ) (x : R) (n : ℕ) (r : Lines × Lines) :=
  gsum q L rich (n-1) t x r.2

theorem hsum_ribbon (q L : ℕ) (rich : Bool) (y n t h : ℕ) (x : R) (D : Deck) :
    hsum q L rich y n t h x D =
      (ribbon (hleft q L rich t x) (hright q L rich t x) (y+2*x) (y+4*x) n D).coeff h := by
  induction D generalizing n h with
  | nil => simp [hsum,ribbon]
  | cons a D ih =>
    rw [hsum,ribbon_step]
    simp only [hleft,hright,hstep,ih]

#print axioms hsum_ribbon
#print axioms gsum_ribbon
#print axioms ribbon_expand


def arrive (u : R) (j t : ℕ) := (Nat.choose j t:R) * 2^t * u^(j-t)

def hit (u v : R) (j t : ℕ) :=
  arrive u j t*v + 4*(if t=0 then 0 else arrive u j (t-1))

theorem term_coeff (a b u v : R) (j t : ℕ) :
    (term a b u v j).coeff t = a*arrive u j t + b*hit u v j t := by
  rw [term,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,
      mul_comm (splitFactor v 4),advance,arrivals,arrivals]
  simp only [hit,arrive,Nat.cast_ofNat]

theorem expand_coeff (F G : ℕ → A → R) (u v : R) (n : ℕ) (D : List A) (t : ℕ) :
    (ribbon F G u v n D).coeff t =
      ∑ i : Fin D.length, (F (n-i.val) D[i.val] * arrive u i.val t +
        G (n-i.val) D[i.val]*hit u v i.val t) := by
  rw [ribbon_expand,finsetSum_coeff]
  simp only [term_coeff]

#print axioms expand_coeff
