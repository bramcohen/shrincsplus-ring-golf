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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
