import Uniform2754HighSourceRollingSeal
import Uniform2754HighSourceJointCalculation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 1600000
section
open Finset
section
open scoped Classical
local instance : DecidableEq Joint.Entry := Classical.typeDecidableEq Joint.Entry

theorem pricesGood (x : Ledger) : good (prices x) := by
  intro p
  unfold prices seed
  split
  · unfold perRole lift
    positivity
  exact le_rfl

theorem runGood (L : List Step) (x : Ledger) : good (run L (prices x)) := by
  induction L with
  | nil => exact pricesGood x
  | cons S L ih =>
    intro z
    exact sum_nonneg fun p h => mul_nonneg (ih p) (entryNN S h z)

def sectionOf (H k h d : ℕ) := ((range (h+1)) ×ˢ (range (h+1))).filter
  fun z => z.1+z.2≤h ∧ k+h+d≤H

def readAt (T : Table) (k h d : ℕ) (z : ℕ × ℕ) : Joint.Entry :=
  ⟨z.1,z.2,T ⟨k,h-z.1-z.2,z.1,z.2,d⟩⟩

def project (T : Table) (H k : ℕ) : Joint.Stream :=
  fun h d => (sectionOf H k h d).image (readAt T k h d)

theorem projection (T : Table) (H k h d i j : ℕ) :
    Joint.packed (project T H k) h d i j =
      ∑ z ∈ sectionOf H k h d,T ⟨k,h-z.1-z.2,z.1,z.2,d⟩ * Joint.factor z.1 z.2 i j := by
  unfold Joint.packed Joint.grid project
  rw [sum_image]
  · rfl
  intro z _ y _ he
  exact Prod.ext (congrArg Joint.Entry.b he) (congrArg Joint.Entry.c he)

theorem projectFits (L : List Step) (x : Ledger) (H k h d : ℕ) :
    Joint.fits (project (run L (prices x)) H k h d) h := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact ⟨runGood L x _,(mem_filter.mp hz).2.1⟩

theorem projectValid (L : List Step) (x : Ledger) (H k : ℕ) :
    Joint.valid (Joint.packed (project (run L (prices x)) H k)) := by
  intro h d i j
  exact sum_nonneg fun a ha => mul_nonneg ((projectFits L x H k h d a ha).1) (by positivity)
#print axioms projection
#print axioms projectValid
end

theorem packedMono (L : List Step) {T U : Table} (H k : ℕ)
    (le : ∀ p,p.load≤H → T p≤U p) (h d i j : ℕ) :
    Joint.packed (project (run L T) H k) h d i j ≤
      Joint.packed (project (run L U) H k) h d i j := by
  rw [projection,projection]
  apply sum_le_sum
  intro z hz
  have m := (mem_filter.mp hz).2
  refine mul_le_mul_of_nonneg_right (runMono L _ (fun p hp => le p ?_)) (by positivity)
  simp only [Census.load] at hp ⊢
  omega

theorem scoreCeiling (u : Joint.Query) (hu : u.grant.ok) (p : ℕ → ℚ) (pp : ∀ i,0≤p i)
    (L : List Step) (x : Ledger) (H k : ℕ) (F : ℕ → ℕ → ℚ)
    (le : ∀ c h,c+h≤H → perRole (lookup x c) h ≤ F c h) :
    Return.score u p (Joint.packed (project (run L (prices x)) H k)) ≤
    Return.score u p (Joint.packed (project (run L (seed F)) H k)) := by
  apply Return.scoreMono u hu pp (projectValid L x H k) (fun _ => le_rfl)
  intro h d i j _
  apply packedMono
  intro z m
  unfold prices seed
  split
  · exact le _ _ (by unfold Census.load at m;omega)
  exact le_rfl
#print axioms scoreCeiling
end

def covered : ℕ → List ℕ → List ℕ → Bool
  | _,[],_ => true
  | _,_::_,[] => false
  | j,x::xs,y::ys => decide (x*256^j ≤ y*j.factorial) && covered (j+1) xs ys

theorem covers {x y : List ℕ} {j : ℕ} (a : covered j x y=true) (i : ℕ) :
    get x i*256^(j+i) ≤ get y i*(j+i).factorial := by
  induction x generalizing j i y with
  | nil => simp [get]
  | cons x xs ih =>
    cases y with
    | nil => simp [covered] at a
    | cons y ys =>
      simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at a
      cases i with
      | zero => exact a.1
      | succ n => simpa only [get,show j+n.succ=j+1+n by omega] using ih a.2 n

def coverAll (x y : Ledger) :=
  (List.range 79).all fun k => covered 0 (lookup x k) (lookup y k)

theorem coveredScore {x y : Ledger} (a : coverAll x y=true)
    (u : Joint.Query) (hu : u.grant.ok) (p : ℕ → ℚ) (pp : ∀ i,0≤p i)
    (L : List Step) {H : ℕ} (small : H ≤ 78) (k : ℕ) :
    Return.score u p (Joint.packed (project (run L (prices x)) H k)) ≤
    Return.score u p (Joint.packed (project (run L (seed (limit y))) H k)) := by
  apply scoreCeiling u hu p pp
  intro c h m
  have b := covers (List.all_eq_true.mp a c (List.mem_range.mpr (by omega))) h
  rw [zero_add] at b
  unfold perRole lift limit
  rw [div_le_iff₀ (by positivity : (0:ℚ)<h.factorial),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast b
#print axioms coveredScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
