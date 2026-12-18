import Uniform2754OrdinaryHistoryProbePoolSilent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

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
#print axioms quietBlock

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
#print axioms quietLast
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
#print axioms quietTwo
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
#print axioms avgComposition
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
#print axioms centerWord
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
