import Uniform2754OrdinaryHistoryProbePoolNormalize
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


local instance poolSilentProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t u : ℕ} {L : List Rim.Label}

def safe (B : Finset Probe) (t : ℕ) (L : List Rim.Label) (u : ℕ) :=
  ∀ q ∈ Rim.tags B t L, ¬(required q ∧ Rim.respondAt rho w d u q)

def quietTotal (B : Finset Probe) (t : ℕ) (L : List Rim.Label) :=
  ∑ u ∈ Icc t 44,if safe rho w d B t L u then 2^(43-u) else (0:ℕ)

theorem safeEarly (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (h : u < t) (hi : u < 44) : safe rho w d B t L u := by
  intro q hq m
  have z := Rim.tagDate guard L t q hq
  cases q with
  | early | cover => exact False.elim m.1
  | last i => exact hi.not_ge m.2.1
  | later s ys =>
    change t ≤ s at z
    have k : s ≤ u := m.2.1
    omega

theorem safeSplit (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) :
    safe rho w d B t (p::L) u ↔
      (p.1=false ∨ ¬(t ≤ u ∧ (u=t ∨ rho.goal t ≤ rho.helper d.2 t))) ∧
        safe rho w d B (t+1) L u := by
  rw [safe,Rim.tags,forall_mem_union]
  refine and_congr ?_ Iff.rfl
  cases k : p.1 <;> simp [Rim.badge,required,Rim.respondAt,lo,hi]

theorem quietStep (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) :
    quietTotal rho w d B t (p::L) =
      (if p.1 then 0 else 2^(43-t)) +
        if p.1 && decide (rho.goal t ≤ rho.helper d.2 t) then 0
        else quietTotal rho w d B (t+1) L := by
  have z : Icc t 44=insert t (Icc (t+1) 44) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [quietTotal,z,sum_insert (by simp)]
  apply congrArg₂ (·+·)
  · have h := safeEarly rho w d (L:=L) guard (Nat.lt_succ_self t) hi
    cases k : p.1 <;> simp [safeSplit rho w d lo hi,k,h]
  have aux (P : Prop) [Decidable P] (f : ℕ → ℕ) :
      (if P then 0 else ∑ i ∈ Icc (t+1) 44,f i) = ∑ i ∈ Icc (t+1) 44,if P then 0 else f i := by
    rw [sum_ite_irrel,sum_const_zero]
  rw [quietTotal,aux]
  apply sum_congr rfl
  intro i h
  have m : t < i := (mem_Icc.mp h).1
  cases k : p.1 <;> by_cases y : rho.goal t ≤ rho.helper d.2 t <;>
    simp [safeSplit rho w d lo hi,k,y,m.le,m.ne']
#print axioms quietStep
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
