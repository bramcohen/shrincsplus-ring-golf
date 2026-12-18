import Uniform2754HighSourceOrbitFirstRoleBatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut.Plan
variable {j B m : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

def actual (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n)
    (c : Chart n k (j+1) (j+12) B) :=
    (∀ u,u≤B → c.row d.frame d.w.width u x b) ∧
    ∃ (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth)
      (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n)
      (e : d.ready B x b S v a), c=d.make l sub e

def applied (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n) :=
  B≤44 ∧ s⊆slotsHere d.w.width d.w.depth ∧ d.permit s x b

theorem printed (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n)
    (u : d.applied s B x b) : ∃ c,d.actual s B x b c := by
  obtain ⟨S,v,a,e⟩ := d.extract u.1 u.2.2
  exact ⟨d.make u.1 u.2.1 e,fun _ stop => d.emitted u.1 u.2.1 e u.2.2 stop,
    u.1,u.2.1,S,v,a,e,rfl⟩

def book (s : Finset Spot) (B : ℕ) : Finset (Chart n k (j+1) (j+12) B) :=
  (BatchPlan.compact (d.applied s B) (d.actual s B) (d.printed s B)).choose

theorem bookActual (c : Chart n k (j+1) (j+12) B) (h : c∈d.book s B) :
    ∃ x b,d.applied s B x b ∧ d.actual s B x b c :=
  (BatchPlan.compact (d.applied s B) (d.actual s B) (d.printed s B)).choose_spec.2 c h

def gate (s : Finset Spot) (B m : ℕ) (p : ℚ) (z : Scale) :=
  ∑ c∈d.book s B,c.amount d.frame d.w.width m p z
def direct (s : Finset Spot) (p : ℚ) :=
  probability (fun x => d.Q x ∧ firstFrame k x j=firstFrame k r j) * p *
    charge d.frame k (j+12) d.w.width (history (markedHistory d.A xs k r j)) univ s

inductive Scheme (n j : ℕ) where
  | basic (p : ℚ) (h : Route n (j+1) 44 p)
  | suffix (B m : ℕ) (p : ℚ) (z : Scale) (h : Route n (j+1) m p)
    (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12 ≤ B) (last : B≤44)

def amount (s : Finset Spot) : Scheme n j → ℚ
  | .basic p _ => d.direct s p
  | .suffix B m p z _ _ _ _ _ => d.gate s B m p z

theorem policy (lo : 29 ≤ n) (hi : n ≤ 73) (sub : s⊆slotsHere d.w.width d.w.depth)
    (u : Scheme n j) :
    avg (fun x => probability (d.permit s x)) ≤ d.amount s u := by
  cases u with
  | basic p h =>
    have z := d.early
    exact forFrame (r:=r) (i:=i) (y:=y) (s:=s) (xs:=xs) (f:=d.frame) (g:=d.w.width)
      (A:=d.A) lo hi (by omega) d.visibleQ h (d.permit s)
      (fun _ _ q => ⟨q.1.1,q.1.2.1,q.1.2.2.1,q.1.2.2.2,q.2⟩)
  | suffix B m p z h start stop cut last =>
    apply Chart.total (f:=d.frame) (g:=d.w.width) z lo hi h start stop cut last (d.book s B)
    intro x b v
    obtain ⟨c,e,a⟩ := (BatchPlan.compact (d.applied s B) (d.actual s B) (d.printed s B)).choose_spec.1
      x b ⟨last,sub,v⟩
    exact ⟨c,e,a.1 _ stop⟩

theorem total (lo : 29 ≤ n) (hi : n ≤ 73) (u : Finset Spot → Scheme n j)
    {q : ℚ} (hq : 1≤q) :
    q^(need n (j+12) d.w.depth d.w.width)*avg (fun x => probability (d.beginAt x)) ≤
      ∑ s∈(slotsHere d.w.width d.w.depth).powerset,
        factor q d.w.width d.w.depth s * d.amount s (u s) := by
  refine (windowBill (xs:=xs) (y:=y) (r:=r) (k:=k) hq d.w d.beginAt
    (fun _ _ h => h.2.2)).trans ?_
  exact sum_le_sum fun s h => mul_le_mul_of_nonneg_left
    (d.policy lo hi (mem_powerset.mp h) (u s)) (factorNN hq _ _ _)
#print axioms total
end AnyCut.Plan
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
