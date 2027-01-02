import Uniform2754RimArithmeticDefPack
import Uniform2754HighSourceOrbitAxes
import Uniform2754OrdinaryHistoryProbePoolSilent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance poolRankProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word)
variable {J : Type} {rho : Ranks J} (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t i : ℕ} {L : List Rim.Label} {x y : RimArithmetic.Word}

def reading (rho : Ranks J) (j : J) (t i n : ℕ) (x y : RimArithmetic.Word) :=
  ∀ k < n,rho.goal (t+k) = x[i+k]?.getD 0 ∧ rho.helper j (t+k) = y[i+k]?.getD 0

theorem readTail {j : J} {n : ℕ} (h : reading rho j t i (n+1) x y) :
    reading rho j (t+1) (i+1) n x y := by
  intro k hk
  rw [Nat.add_assoc,add_comm 1 k,Nat.add_assoc i,add_comm 1 k]
  exact h _ (Nat.succ_lt_succ hk)

theorem labelLength (t : ℕ) (L : List Rim.Label) : (labeled w t L).length=L.length := by
  induction L generalizing t with
  | nil => rfl
  | cons p L ih => simp only [labeled,List.length_cons,ih]

theorem quietBlock (guard : ∀ q ∈ B,∀ s,Rim.future s q)
    (lo : 36 ≤ t) (hi : t+L.length ≤ 44) (T : List Rim.Label)
    (r : reading rho d.2 t i L.length x y) :
    quietTotal rho w d B t (L ++ T) =
      RimArithmetic.depart i (labeled w t L) x y * 2^(44-(t+L.length)) +
      if RimArithmetic.clears i (labeled w t L) x y then
        quietTotal rho w d B (t+L.length) T else 0 := by
  induction L generalizing t i with
  | nil => simp [labeled,RimArithmetic.depart,RimArithmetic.clears]
  | cons p L ih =>
    simp only [List.length_cons] at hi r ⊢
    have e : 43-t=L.length+(44-(t+(L.length+1))) := by omega
    have m := r 0 (by omega)
    simp only [Nat.add_zero] at m
    rw [List.cons_append,quietStep rho w d guard lo (by omega) p,
      ih (by omega) (by omega) (readTail r),
      show t+1+L.length=t+(L.length+1) by omega,e,pow_add,labeled,
      RimArithmetic.depart,RimArithmetic.clears,m.1,m.2]
    cases s : p.1 <;> by_cases v : x[i]?.getD 0 ≤ y[i]?.getD 0
    · simp [Rim.orient,s,add_mul,add_assoc,labelLength]
    · simp [Rim.orient,s,add_mul,add_assoc,labelLength]
    · simp [Rim.orient,s,v,not_lt.mpr v]
    · simp [Rim.orient,s,v,lt_of_not_ge v]

def four (f : ℕ → ℕ) (t : ℕ) : RimArithmetic.Word :=
  List.ofFn (fun i : Fin 4 => f (t+i.val))

theorem readFour (rho : Ranks J) (j : J) (t : ℕ) :
    reading rho j t 0 4 (four rho.goal t) (four (rho.helper j) t) := by
  intro k h
  interval_cases k <;> exact ⟨rfl,rfl⟩

def cleared (rho : Ranks J) (w : Path) (B : Finset Probe) (c : PhysicalRanks.Column) :=
  ∀ i : Fin 4,Probe.last i ∈ B → ¬Masks.supplies
      ⟨w.site 44,c.1,c.2.1,rho.column c⟩ (endAt w rho.last) i

theorem quietLast (rho : Ranks J) (B : Finset Probe) (guard : ∀ q ∈ B,∀ s,Rim.future s q) :
    quietTotal rho w d B 44 [] = if cleared rho w B d.1 then 1 else 0 := by
  have h : safe rho w d B 44 [] 44 ↔ cleared rho w B d.1 := by
    constructor
    · intro p i u y
      exact p _ u ⟨trivial,le_rfl,y⟩
    intro p q h k
    cases q with
    | early | cover => exact False.elim k.1
    | last i => exact p i h k.2.2
    | later s ys => exact (Nat.not_le_of_lt k.1.2.1) (guard _ h 44)
  simp only [quietTotal,Icc_self,sum_singleton,h]
  <;> rfl
def liveAt (p : RimArithmetic.Pattern) (x y : RimArithmetic.Word) (u : ℚ) : ℚ :=
  ((RimArithmetic.depart 0 p x y:ℚ) +
    if RimArithmetic.clears 0 p x y then u else 0)/16

def wordValue (w : Path) (rho : Ranks J) (t : ℕ) (L : List Rim.Label) (y : RimArithmetic.Word) :=
  liveAt (labeled w t L) (four rho.goal t) y

variable (rho : Ranks J) {T : List Rim.Label}

theorem quietTwo (guard : ∀ q ∈ B,∀ s,Rim.future s q)
    (l : L.length=4) (r : T.length=4) :
    (quietTotal rho w d B 36 (L ++ T):ℚ) / 256 =
      wordValue w rho 36 L (four (rho.helper d.2) 36)
        (wordValue w rho 40 T (four (rho.helper d.2) 40)
          (if cleared rho w B d.1 then 1 else 0)) := by
  have p := quietBlock (rho:=rho) (L:=L) (t:=36) (i:=0)
    (x:=four rho.goal 36) (y:=four (rho.helper d.2) 36) w d guard le_rfl (by omega) T
    (by rw [l];exact readFour _ _ _)
  have q := quietBlock (rho:=rho) (L:=T) (t:=40) (i:=0)
    (x:=four rho.goal 40) (y:=four (rho.helper d.2) 40) w d guard (by decide) (by omega) []
    (by rw [r];exact readFour _ _ _)
  rw [l,show 36+4=40 by decide,show (2:ℕ)^(44-40)=16 by decide] at p
  rw [List.append_nil,r,show 40+4=44 by decide,quietLast w d rho B guard] at q
  rw [p,q]
  simp only [wordValue,liveAt,Nat.sub_self,pow_zero,mul_one,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]
  split_ifs <;> push_cast <;> ring
end Seam.Pool
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


variable {J : Type} [Fintype J] (v : J → ℚ) (rho : Ranks J)

def avg (f : RimArithmetic.Word → ℚ) :=
  (RimArithmetic.words.map fun z => (z.2:ℚ) * f z.1).sum / 2025

def helperLaw : Prop := ∀ f : RimArithmetic.Word → RimArithmetic.Word → ℚ,
  (∑ j,v j * f (four (rho.helper j) 36) (four (rho.helper j) 40)) =
  avg (fun x => avg (f x))

def affine (p : RimArithmetic.Pattern) (x : RimArithmetic.Word) (u : ℚ) :=
  ((RimArithmetic.a p x:ℚ)+(RimArithmetic.b p x:ℚ)*u)/32400

theorem listAffine (p : RimArithmetic.Pattern) (x : RimArithmetic.Word) (u : ℚ)
    (l : List (RimArithmetic.Word × ℕ)) :
    (l.map (fun z => (z.2:ℚ)*liveAt p x z.1 u)).sum =
      (((l.map fun z => RimArithmetic.depart 0 p x z.1*z.2).sum:ℕ) +
       (((l.map fun z => if RimArithmetic.clears 0 p x z.1 then z.2 else 0).sum:ℕ):ℚ)*u)/16 := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [liveAt,Nat.cast_add,Nat.cast_mul]
    split <;> push_cast <;> ring

theorem avgAffine (p : RimArithmetic.Pattern) (x : RimArithmetic.Word) (u : ℚ) :
    avg (fun y => liveAt p x y u) = affine p x u := by
  rw [avg,listAffine,affine,RimArithmetic.a,RimArithmetic.b,RimArithmetic.exits,RimArithmetic.lose]
  ring

theorem avgComposition (p : RimArithmetic.Pattern) (x : RimArithmetic.Word) (u : ℚ)
    (q : RimArithmetic.Pattern) (y z : RimArithmetic.Word) :
    avg (fun k => liveAt p x z (liveAt q y k u)) =
    liveAt p x z (affine q y u) := by
  rw [←avgAffine]
  have h := RimArithmetic.rankTotals.2
  have mass : (RimArithmetic.words.map fun e => (e.2:ℚ)).sum = 2025 := by
    have q := congrArg (fun x : ℕ => (x:ℚ)) h
    push_cast at q
    simpa only [List.map_map,Function.comp_def] using q
  have e (f : RimArithmetic.Word → ℚ) (a b : ℚ) :
      avg (fun k => (a+b*f k)/16)=(a+b*avg f)/16 := by
    have fac (l : List (RimArithmetic.Word × ℕ)) :
        (l.map fun z => (z.2:ℚ)*((a+b*f z.1)/16)).sum =
          (l.map fun z => (z.2:ℚ)).sum*a/16+
          b*(l.map fun z => (z.2:ℚ)*f z.1).sum/16 := by
      induction l with
      | nil => simp
      | cons z l ih => simp only [List.map_cons,List.sum_cons,ih];ring
    rw [avg,fac,mass,avg]
    ring
  by_cases m : RimArithmetic.clears 0 p x z=true
  · simp only [liveAt,if_pos m]
    simpa only [one_mul,liveAt] using e (fun k => liveAt q y k u) (RimArithmetic.depart 0 p x z) 1
  simp only [liveAt,if_neg m]
  simpa only [zero_mul] using e (fun k => liveAt q y k u) (RimArithmetic.depart 0 p x z) 0
end Seam.Pool
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance poolWordProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {L T : List Rim.Label} {B : Finset Probe}

theorem columnAffine (p : RimArithmetic.Pattern) (x : RimArithmetic.Word)
    (u : PhysicalRanks.Column → ℚ) :
    (∑ c,affine p x (u c))/1020 = affine p x ((∑ c,u c)/1020) := by
  simp only [affine,←sum_div,sum_add_distrib,←mul_sum,sum_const,card_univ,
    PhysicalRanks.cardColumn,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem avgHelper (h : helperLaw v rho) (u : ℚ) (L T : List Rim.Label) :
    (∑ j,v j * wordValue w rho 36 L (four (rho.helper j) 36)
      (wordValue w rho 40 T (four (rho.helper j) 40) u)) =
    affine (labeled w 36 L) (four rho.goal 36)
      (affine (labeled w 40 T) (four rho.goal 40) u) := by
  rw [h (fun x y => wordValue w rho 36 L x (wordValue w rho 40 T y u))]
  simp only [wordValue,avgComposition,avgAffine]

theorem centerWord (h : helperLaw v rho) (guard : ∀ q ∈ B,∀ s,Rim.future s q)
    (l : L.length=4) (r : T.length=4) (e : Rim.Key)
    (p : e.1.program=L++T) (b : e.2=B) :
    Rim.centerCount v rho w e / 256 =
    affine (labeled w 36 L) (four rho.goal 36)
      (affine (labeled w 40 T) (four rho.goal 40) ((base w rho B:ℚ)/1020)) := by
  have z : (base w rho B:ℚ) =
      ∑ c : PhysicalRanks.Column,if cleared rho w B c then 1 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,base]
    refine congrArg (fun s : Finset PhysicalRanks.Column => (s.card:ℚ)) ?_
    ext c
    rw [mem_filter,mem_filter]
    rfl
  rw [z,←columnAffine,←columnAffine]
  rw [Rim.centerCount,Fintype.sum_prod_type,sum_div,sum_div]
  apply sum_congr rfl
  intro c _
  rw [←avgHelper h _ L T,sum_div,sum_div]
  apply sum_congr rfl
  intro j _
  have eq : (∑ u ∈ Icc 36 44, if Rim.allowed rho w e (c,j) u then 2^(43-u) else (0:ℕ)) =
      quietTotal rho w (c,j) B 36 (L++T) := by
    apply sum_congr rfl
    intro u _
    refine if_congr ?_ rfl rfl
    rw [Rim.allowed,p,b]
    rfl
  rw [eq]
  have q := quietTwo w (c,j) rho guard l r
  change v j / 1020 * (quietTotal rho w (c,j) B 36 (L++T):ℚ) / 256 = _
  rw [mul_div_assoc,q]
  ring
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open _root_.Alias29.Alphabet
def digitsLast (i : ℕ) : RimArithmetic.Word :=
  [digit (word last i) 0,digit (word last i) 1,digit (word last i) 2,digit (word last i) 3]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
set_option exponentiation.threshold 50000 in
theorem packedLast :
    (List.range 2025).map digitsLast =
    RimArithmetic.words.flatMap (fun z => List.replicate z.2 z.1) := by
  decide +kernel

theorem uniformLast (f : RimArithmetic.Word → ℚ) :
    (∑ i : Fin 2025, f (digitsLast i.val)) / 2025 = avg f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (digitsLast i)),←List.toFinset_range,
    List.sum_toFinset _ List.nodup_range,←Function.comp_def (f := f) (g := digitsLast),
    ←List.map_map,packedLast,avg]
  suffices ∀ L : List (RimArithmetic.Word × ℕ),
      ((L.flatMap (fun z => List.replicate z.2 z.1)).map f).sum =
      (L.map fun z => (z.2:ℚ) * f z.1).sum by rw [this]
  intro L
  induction L with
  | nil => rfl
  | cons z L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_replicate,List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,ih]

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754

theorem pairLast (f : RimArithmetic.Word → RimArithmetic.Word → ℚ) :
    Reentry.avg (fun p : Vector11 => f (four (Paths.ordinary p) 36) (four (Paths.ordinary p) 40)) =
      avg (fun x => avg (f x)) := by
  let F : Fin 2025 → Fin 2025 → ℚ := fun x y => f (digitsLast x.val) (digitsLast y.val)
  change Reentry.avg (fun p : Vector11 => F (p 9) (p 10)) = _
  refine (HighSource.wordMean 9 10 (by decide) F).trans ?_
  change Reentry.avg (fun x : Fin 2025 => Reentry.avg (F x)) = _
  simp only [Reentry.avg,Fintype.card_fin,Nat.cast_ofNat,F]
  simp_rw [uniformLast]
  exact uniformLast (fun x => avg (f x))

theorem vectorLaw (rho : Ranks Vector11) (g : rho.helper = Paths.ordinary) :
    helperLaw (fun _ => 1 / (Fintype.card Vector11:ℚ)) rho := by
  intro f
  rw [g,←pairLast,←mul_sum,one_div,inv_mul_eq_div]
  rfl

theorem weightedLaw (v : Vector11 → ℚ) (rho : Ranks Vector11) (g : rho.helper = Paths.ordinary)
    (one : ∑ p,v p = 1)
    (left : ∀ p a,v (Function.update p 9 a)=v p)
    (right : ∀ p a,v (Function.update p 10 a)=v p) :
    helperLaw v rho := by
  intro f
  let _ : ∀ a : Fin 11, Nonempty (Fin (radix a.val)) :=
    fun a => ⟨⟨0,(Paths.limits a.val).1⟩⟩
  let F : Fin 2025 → Fin 2025 → ℚ := fun x y => f (digitsLast x.val) (digitsLast y.val)
  have e := HighSource.twoIndependent (fun a : Fin 11 => Fin (radix a.val)) 9 10
      (by decide) v F left right
  rw [←HighSource.wordMean 9 10 (by decide) F] at e
  rw [g,←pairLast]
  change (∑ p : Vector11,v p * F (p 9) (p 10)) =
    Reentry.avg (fun p : Vector11 => F (p 9) (p 10))
  unfold Reentry.avg at e ⊢
  rw [one,one_div,inv_mul_eq_div] at e
  have nz : (Fintype.card Vector11:ℚ) ≠ 0 := by positivity
  exact (div_left_inj' nz).mp e

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Polynomial
open RimArithmetic (rankPoly Word)
theorem linearDegree (a b k : ℕ) :
    natDegree ((C b * Polynomial.X + C a : Polynomial ℕ)^k) ≤ k := by
  have step : natDegree (C b * Polynomial.X + C a : Polynomial ℕ) ≤ 1 := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact (natDegree_mul_le).trans (by simp)
  simpa using natDegree_pow_le_of_le k step

theorem rankEval (p : RimArithmetic.Pattern) (t : Word) (c f : ℕ) (u : ℚ) :
    (∑ i ∈ range (c+f+1), (RimArithmetic.coeff p t c f i:ℚ)*u^i) =
      ((RimArithmetic.a p t:ℚ)+RimArithmetic.b p t*u)^c *
      ((RimArithmetic.x 0 p t:ℚ)+RimArithmetic.y 0 p t*u)^f := by
  have degree : (rankPoly p t c f).natDegree < c+f+1 := by
    unfold rankPoly
    exact Nat.lt_succ_of_le (natDegree_mul_le.trans
      (Nat.add_le_add (linearDegree _ _ _) (linearDegree _ _ _)))
  have e := eval₂_eq_sum_range' (Nat.castRingHom ℚ) degree u
  simp only [RimArithmetic.rankPoly_coeff,Nat.coe_castRingHom] at e
  rw [←e,rankPoly]
  simp only [eval₂_mul,eval₂_pow,eval₂_add,eval₂_C,eval₂_X,Nat.coe_castRingHom]
  rw [add_comm (_ * u),add_comm (_ * u)]

def primary (p : RimArithmetic.Pattern) (t : Word) (u : ℚ) :=
  ((RimArithmetic.x 0 p t:ℚ)+RimArithmetic.y 0 p t*u)/32400

theorem evalNormalized (p : RimArithmetic.Pattern) (t : Word) (c f : ℕ) (u : ℚ) :
    (∑ i ∈ range (c+f+1), (RimArithmetic.coeff p t c f i:ℚ)*u^i) /
        (32400^(c+f)*256^f) =
      affine p t u ^ c * (primary p t u/256)^f := by
  rw [rankEval,affine,primary,pow_add,div_pow,div_pow,div_pow]
  ring
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word Pattern rankRate)

theorem wordPowers (p : RimArithmetic.Pattern) (c f : ℕ) (u : ℚ)
    (L : List (Word × ℕ)) :
    (∑ i ∈ range (c+f+1),
      ((L.map fun z => z.2 * RimArithmetic.coeff p z.1 c f i).sum:ℚ) /
          (32400^(c+f+1) * 256^f) * u^i) =
    (L.map fun z => (z.2:ℚ) *
      (affine p z.1 u ^ c * (primary p z.1 u/256)^f)).sum / 32400 := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_div,add_mul,
      sum_add_distrib]
    rw [ih,←evalNormalized]
    apply congrArg (· + _)
    rw [sum_div,mul_sum,sum_div]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem avgPowers (p : RimArithmetic.Pattern) (c f : ℕ) (u : ℚ) :
    (∑ i ∈ range (c+f+1), RimArithmetic.rankRate p c f i * u^i) =
      avg (fun t => affine p t u ^ c * (primary p t u/256)^f) / 16 := by
  unfold RimArithmetic.rankRate avg
  rw [wordPowers]
  ring

theorem binomial (x y : ℚ) (n : ℕ) :
    (∑ j ∈ range (n+1), (n.choose j:ℚ) * x^(n-j) * y^j) = (x+y)^n := by
  rw [add_comm x,add_pow]
  apply sum_congr rfl
  intro i _
  ring

theorem avgSum {α : Type} (S : Finset α) (g : α → Word → ℚ) (d : α → ℚ) :
    (∑ i ∈ S,d i * avg (g i)) = avg (fun t => ∑ i ∈ S,d i * g i t) := by
  unfold avg
  simp only [←mul_div_assoc,←sum_div]
  apply congrArg (· / (2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]
    rw [mul_sum (a := (z.2:ℚ))]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word rankRate rationalRow)

theorem listRange (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n,f i := by
  rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range]

theorem rowInner (p : RimArithmetic.Pattern) (c f n : ℕ) (u v x : ℚ) :
    (∑ i ∈ range (c+f+1),rankRate p c f i *
      ∑ j ∈ range (n+1),(n.choose j:ℚ)*x^(n-j)*(u^i*v^j)) =
      (x+v)^n * avg (fun t => affine p t u^c * (primary p t u/256)^f) / 16 := by
  have step (i : ℕ) :
      (∑ j ∈ range (n+1),(n.choose j:ℚ)*x^(n-j)*(u^i*v^j)) = (x+v)^n * u^i := by
    rw [←binomial,sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [step]
  rw [mul_div_assoc,←avgPowers,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem rowValue (p : RimArithmetic.Pattern) (A c h d : ℕ) (v : RimArithmetic.Cut)
    (u y : ℚ) :
    rationalRow A (fun _ i j => u^i*y^j) p v d c h =
      avg (fun t => affine p t u^c *
        (((A:ℚ)-d)/256+y+primary p t u/256)^h) / 16 := by
  unfold rationalRow
  simp only [listRange,rowInner]
  simp only [←mul_div_assoc,←mul_assoc,←sum_div]
  rw [avgSum (g := fun f t => affine p t u^c * (primary p t u/256)^f)]
  apply congrArg (· / (16:ℚ))
  apply congrArg avg
  funext t
  rw [←binomial,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word rankRate rationalRow)

theorem rowCombination {α : Type} (S : Finset α) (m : α → ℚ) (T : α → RimArithmetic.Rates)
    (A : ℕ) (p : RimArithmetic.Pattern) (v : RimArithmetic.Cut) (d c h : ℕ) :
    rationalRow A (fun z i j => ∑ a ∈ S,m a*T a z i j) p v d c h =
      ∑ a ∈ S,m a * rationalRow A (T a) p v d c h := by
  unfold rationalRow
  simp only [listRange,mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro f _
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  ring

theorem rowMixture {α : Type} (S : Finset α) (m x y : α → ℚ) (T : RimArithmetic.Rates)
    (A : ℕ) (p : RimArithmetic.Pattern) (v : RimArithmetic.Cut) (d c h : ℕ)
    (price : ∀ i j,i+j≤c+h → T v i j = ∑ a ∈ S,m a*(x a^i*y a^j)) :
    rationalRow A T p v d c h =
      ∑ a ∈ S,m a * (avg (fun t => affine p t (x a)^c *
        (((A:ℚ)-d)/256+y a+primary p t (x a)/256)^h) / 16) := by
  let R : α → RimArithmetic.Rates := fun a _ i j => x a^i * y a^j
  suffices rationalRow A T p v d c h =
      rationalRow A (fun z i j => ∑ a ∈ S,m a*R a z i j) p v d c h by
    rw [this,rowCombination]
    simp only [R,rowValue]
  unfold rationalRow
  simp only [listRange]
  apply sum_congr rfl
  intro f hf
  apply congrArg ((h.choose f:ℚ) * ·)
  apply sum_congr rfl
  intro i hi
  apply congrArg (rankRate p c f i * ·)
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hf hi hj
  rw [price i j (by omega)]

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance familyProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

structure Family (α : Type) where
  domain : Finset α
  weight : α → ℚ
  center : α → ℚ
  active : α → ℚ

variable {α : Type}
def Family.power (Z : Family α) (n k : ℕ) : ℚ :=
  ∑ a ∈ Z.domain,Z.weight a*(Z.center a^n*Z.active a^k)

def Prices (T : RimArithmetic.Rates) (Z : Rim.Span → Family α) :=
  ∀ U n k,n+k ≤ 78 → T (cut U) n k=(Z U).power n k

abbrev GuardDraw := PhysicalRanks.Column × Finset Probe
variable {J : Type} (target : PhysicalRanks.Column → Path) (rho : PhysicalRanks.Column → Ranks J)

def guardFamily (U : Rim.Span) : Family GuardDraw where
  domain := univ ×ˢ guardSet.powerset
  weight z := (-1:ℚ)^z.2.card / 1020
  center z := (base (target z.1) (rho z.1) z.2:ℚ)/1020
  active z := ((Rim.five (rho z.1) (target z.1) U z.2:ℚ)/1020)/256

theorem guardPrices (a : ∀ c,(target c).dir 44=c.1)
    (b : ∀ c,(target c).dir 45=c.2.1)
    (goal : ∀ c,(rho c).last=PhysicalRanks.word c.2.2.1)
    (hc : ∀ c d,(rho c).column d=PhysicalRanks.word d.2.2.1) :
    Prices (RimArithmetic.normalized 1020 RimArithmetic.guards) (guardFamily target rho) := by
  intro U n k size
  rw [←guardAverage target rho a b goal hc U n k size,Family.power,guardFamily]
  rw [sum_product,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro B _
  simp only [guardMoment]
  ring

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance blockProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {α : Type}

abbrev SlotDraw := Σ _ : List Bool, Finset Probe
abbrev BlockDraw (α : Type) := Σ _ : SlotDraw, α × Fin 2025

variable (w : List Bool → Path) (t : ℕ) (U : Rim.Span)
    (Z : List Bool → Rim.Span → Family α)

def selections : Finset SlotDraw :=
  (Tree.words 4).sigma fun ys => (stack (w ys) t 4).powerset

def message (s : SlotDraw) := Rim.compile (w s.1) (Rim.decode s.2) t 4 U
def shape (s : SlotDraw) := labeled (w s.1) t (message w t U s).program
def child (s : SlotDraw) := Z s.1 (message w t U s).last

def blockFamily (A : ℕ) : Family (BlockDraw α) where
  domain := (selections w t).sigma fun s => (child w t U Z s).domain ×ˢ univ
  weight z := (-1:ℚ)^z.1.2.card * (child w t U Z z.1).weight z.2.1 / 32400
  center z := affine (shape w t U z.1) (digitsLast z.2.2.val) ((child w t U Z z.1).center z.2.1)
  active z := ((A:ℚ)-(message w t U z.1).count)/256+(child w t U Z z.1).active z.2.1 +
    primary (shape w t U z.1) (digitsLast z.2.2.val) ((child w t U Z z.1).center z.2.1)/256

theorem unroll (A c h : ℕ) :
    (blockFamily w t U Z A).power c h =
      ∑ ys ∈ Tree.words 4,∑ D ∈ (stack (w ys) t 4).powerset,
      ∑ a ∈ (child w t U Z ⟨ys,D⟩).domain,∑ i : Fin 2025,
        let z : BlockDraw α := ⟨⟨ys,D⟩,a,i⟩
        (blockFamily w t U Z A).weight z *
        ((blockFamily w t U Z A).center z^c*(blockFamily w t U Z A).active z^h) := by
  unfold Family.power
  simp only [blockFamily,selections,Finset.sum_sigma,Finset.sum_product]

end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
