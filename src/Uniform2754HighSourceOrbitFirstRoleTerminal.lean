import Uniform2754HighSourceOrbitFirstRoleProjection
import Uniform2754HighSourceOrbitFirstRolePlain
import Uniform2754HighSourceOrbitFirstRoleAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B a m : ℕ} {H : Ticket → Prop} {p : ℚ}
def fixed (k : Fin 3) (a m B : ℕ) (H : Ticket → Prop) (bs : List Bool)
    (b : Bucket n) (x : Ticket) := passed k b H a m x ∧ turns x B bs

def price (p : ℚ) (B m : ℕ) := p*2048/2^(min 11 (B-m))

theorem pathNN (h : Route n a m p) : 0 ≤ p := by
  induction h with
  | skip => exact zero_le_one
  | probe _ _ _ _ h => exact mul_nonneg h (by unfold gateRate;positivity)

theorem select (lo : 29 ≤ n) (hi : n ≤ 73)
    (e : Exposed k a H) (path : Route n a m p) (start : a ≤ m) (stop : m ≤ B)
    (l : B ≤ 44) (bs : List Bool) (len : B+bs.length=46)
    {A : Family n} {D : Fin n → Option Spot} {S : Finset (Fin n)} (used : S.Nonempty)
    (vis : ∀ i,Exposed k t (A i)) (time : ∀ i,t+stamp D i≤46)
    (hj : ∀ i,stamp D i≤11) (cut : t≤B)
    (v : Fin n → Role) (ok : ∀ i∈S,allowed B (v i))
    (V : ℕ → Fin n → ℚ) (nn : ∀ r i,0 ≤ V r i)
    (gain : ∀ U∈pairs S, ∀ i∈U,((2:ℚ)^stamp D i-1)^(U.card-1) ≤ (V U.card i)^U.card) :
    avg (fun x => probability (event k B (fixed k a m B H bs)
      (joint k B false (held k f t g A D) S v) x)) ≤
    (probability H / 2^bs.length * price p B m) *
    (probability (history (held k f t g A D)) *
      (base t B ^ S.card / ∏ i∈S,(2:ℚ)^(v i).bits.length) * plain t B S V) := by
  obtain ⟨i,u,mx⟩ := exists_max_image S (fun i => extra t (B+(v i).lag) (stamp D i)) used
  have auth (b : Bucket n) (y : Site) :
      atPin k (fixed k a m B H bs b) B y ≤
        probability H / 2^bs.length * price p B m / 2048 := by
    refine (projected b e lo hi path start stop bs len.le (by omega) y).trans ?_
    unfold price
    exact le_of_eq (by ring)
  have paid : 0 ≤ probability H / 2^bs.length * price p B m := by
    exact mul_nonneg (div_nonneg (probNN _) (by positivity))
      (div_nonneg (mul_nonneg (pathNN path) (by norm_num)) (by positivity))
  have res := pricedPhase (f:=f) (g:=g) (D:=D) v u vis time (hj i) cut
    (fun j b => (ok j b).2.1.le) (fixed k a m B H bs) paid (fun b y _ => auth b y)
  refine res.trans (mul_le_mul_of_nonneg_left ?_ paid)
  have each (i : Fin n) : 0 ≤ fee t (B+(v i).lag) (v i).bits := by unfold fee base;positivity
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (probNN _))
    (simple (t:=t) (B:=B) (l:=fun i => (v i).lag) (j:=stamp D) V nn gain u mx)
    (prod_nonneg fun _ _ => by unfold excess;positivity)
    (mul_nonneg (probNN _) (by unfold base;positivity))
  rw [←prod_const,←prod_div_distrib]
  exact prod_le_prod (fun i _ => each i) (fun i _ => feeBound _ _ _ _)
#print axioms select
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
