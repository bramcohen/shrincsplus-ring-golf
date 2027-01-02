import Uniform2754HighSourceOrbitFirstRoleCover
import Uniform2754HighSourceOrbitFirstWeights
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

structure Offers (t : ℕ) (D : Fin n → Option Spot) (S : Finset (Fin n)) (v : Fin n → Role) where
  L : ℕ → Fin n → ℚ
  V : ℕ → Fin n → ℚ
  lp : ∀ r i,0 ≤ L r i
  vp : ∀ r i,0 ≤ V r i
  age : ∀ U∈pairs S, ∀ i∈U,
    (2:ℚ)^((36+(v i).lag-(t+11))*(U.card-1))*(L U.card i)^U.card ≥ 1
  gain : ∀ U∈pairs S, ∀ i∈U,((2:ℚ)^stamp D i-1)^(U.card-1) ≤ (V U.card i)^U.card

variable {D : Fin n → Option Spot} {S : Finset (Fin n)} {v : Fin n → Role}

def quote (a : Offers t D S v) :=
   (∏ i∈S,fee t (36+(v i).lag) (v i).bits) *
     (1+∑ U∈pairs S,(∏ i∈U,a.L U.card i) * ∏ i∈U,a.V U.card i)

theorem bill (a : Offers t D S v) (someRole : S.Nonempty)
    (valid : ∀ i∈S,legal (v i)) {A : Family n} (vis : ∀ i,Exposed k t (A i))
    (time : ∀ i,t+stamp D i≤46) (hj : ∀ i,stamp D i≤11) (cut : t≤36)
    {Q : Ticket → Prop} {w : ℕ} (e : Exposed k w Q) (early : w+11≤36)
    (bs : List Bool) (late : bs.length=10) :
    avg (fun x => Masks.ind (Q x ∧ turns x 36 bs) *
      probability (joint k 36 false (held k f t g A D) S v ((Event.path k x).site 36))) ≤
      probability Q / 1024 * (probability (history (held k f t g A D)) * quote a) := by
  obtain ⟨b,m,mx⟩ := exists_max_image S (fun i => extra t (36+(v i).lag) (stamp D i)) someRole
  have ok (i : Fin n) (iS : i∈S) : 36+(v i).lag+(v i).bits.length≤46 := by
    have r := (valid i iS).2.1
    omega
  have u := physicalVisits (f:=f) (g:=g) false v m D vis time (hj b) cut ok e early bs (by omega)
  rw [late,show (2:ℚ)^10=1024 by norm_num] at u
  refine u.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (probNN _) (by norm_num)))
  unfold quote
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) (probNN _)
  · exact paidSet (c:=fun i => 36+(v i).lag) (t:=t) (j:=stamp D)
      a.L a.V a.lp a.vp a.age a.gain m mx
  exact prod_nonneg fun i _ => by unfold fee base;positivity
#print axioms bill
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

structure Cell (n : ℕ) (k : Fin 3) (t : ℕ) where
  Q : Ticket → Prop
  H : Family n
  D : Fin n → Option Spot
  S : Finset (Fin n)
  v : Fin n → Role
  bs : List Bool
  pay : Offers t D S v
  someRole : S.Nonempty
  valid : ∀ i∈S,legal (v i)
  vis : ∀ i,Exposed k t (H i)
  time : ∀ i,t+stamp D i≤46
  early : ∀ i,stamp D i≤11
  target : Exposed k 25 Q
  late : bs.length=10

namespace Cell
variable (d : Cell n k t)
def row (f : FrameOf) (g : ℤ) (x : Ticket) (b : Bucket n) :=
  (d.Q x ∧ turns x 36 d.bs) ∧
  joint k 36 false (held k f t g d.H d.D) d.S d.v ((Event.path k x).site 36) b

def cost (f : FrameOf) (g : ℤ) :=
  probability d.Q / 1024 * (probability (history (held k f t g d.H d.D)) * quote d.pay)

theorem one (cut : t≤36) (f : FrameOf) (g : ℤ) :
    avg (fun x => probability (d.row f g x)) ≤ d.cost f g := by
  refine le_trans (avgMono ?_) (bill (f:=f) (g:=g) d.pay d.someRole d.valid
    d.vis d.time d.early cut d.target (by decide) d.bs d.late)
  intro x
  by_cases m : d.Q x ∧ turns x 36 d.bs
  · rw [show Masks.ind (d.Q x ∧ turns x 36 d.bs)=1 by simp [Masks.ind,m],one_mul]
    exact probMono fun _ z => z.2
  have none : d.row f g x = fun _ => False := by
    funext b; exact propext ⟨fun u => m u.1,False.elim⟩
  simp only [none,probability,Masks.ind,if_neg m,zero_mul,if_false,avgConst,le_refl]

theorem union {I : Type} (cut : t≤36) (U : Finset I) (C : I → Cell n k t)
    (P : Ticket → Bucket n → Prop)
    (cov : ∀ x b,P x b → ∃ i∈U,(C i).row f g x b) :
    avg (fun x => probability (P x)) ≤ ∑ i∈U,(C i).cost f g := by
  refine le_trans ?_ (sum_le_sum (s:=U) (fun i _ => (C i).one cut f g))
  rw [←averageSum]
  exact avgMono fun x => bucketUnion _ U (fun i => (C i).row f g x) _
    (cov x) (fun _ _ => le_rfl)
#print axioms union
end Cell
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
