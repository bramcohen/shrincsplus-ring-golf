import Uniform2754CompleteEnlarge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Density
variable {s n : ℕ}

def shifted (A : Finset (Fin n)) (y : Site) (z : Fin n → Key s) : Fin n → Key s :=
  fun i => if i ∈ A then (y + (z i).1, (z i).2) else z i

def meanBound (s : ℕ) (S : Finset Seed) (d : ℚ) :=
  ∀ v : Fin (46-s) → Bool, ((S.filter fun x => (key s x).2 = v).card : ℚ) ≤
    2049 * (d * 2^s)

theorem fiberSum (S : Finset Seed) (z : Key s) :
    (∑ y : Site, ((fiber S (y + z.1, z.2)).card : ℚ)) =
      ((S.filter fun x => (key s x).2 = z.2).card : ℚ) := by
  refine (Equiv.sum_comp (Equiv.addRight z.1) (fun u => ((fiber S (u,z.2)).card : ℚ))).trans ?_
  have e (u : Site) : fiber S (u,z.2) =
      (S.filter fun x => (key s x).2 = z.2).filter fun x => (key s x).1 = u := by
    ext x
    simp only [fiber,mem_filter,Prod.ext_iff]
    tauto
  simp_rw [e]
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun x _ => mem_univ (key s x).1)]

def shiftPerm (A : Finset (Fin n)) (y : Site) : Equiv (Fin n → Key s) (Fin n → Key s) where
  toFun := shifted A y
  invFun := shifted A (-y)
  left_inv z := by
    funext i
    by_cases m : i ∈ A <;> simp [shifted,m]
  right_inv z := by
    funext i
    by_cases m : i ∈ A <;> simp [shifted,m]

theorem averagedProduct (h : s ≤ 46) (S : Fin n → Finset Seed) (A : Finset (Fin n))
    (d : Fin n → ℚ) (p : Fin n) (hp : p ∈ A) (pivot : meanBound s (S p) (d p))
    (bound : ∀ i ∈ A.erase p, bounded s (S i) (d i))
    (z : Fin n → Key s) :
    (∑ y : Site, ∏ i, ((fiber (S i) (shifted A y z i)).card : ℚ)) ≤
      2049 * (∏ i ∈ A, d i) * ∏ i, ((fiber (expand S A i) (z i)).card : ℚ) := by
  let b := fun i => (if i ∈ A then d i else 1) * ((fiber (expand S A i) (z i)).card : ℚ)
  let f := fun (y : Site) i => ((fiber (S i) (shifted A y z i)).card : ℚ)
  have small (y : Site) (i : Fin n) (hi : i ∈ univ.erase p) : f y i ≤ b i := by
    dsimp only [f,b,shifted,expand]
    by_cases m : i ∈ A
    · rw [if_pos m,if_pos m,if_pos m,fullFiber h,Nat.cast_pow,Nat.cast_ofNat]
      exact bound i (mem_erase.mpr ⟨(mem_erase.mp hi).1,m⟩) _
    simp [m]
  have large : (∑ y, f y p) ≤ 2049 * b p := by
    simp only [f,b,shifted,hp,↓reduceIte,expand,fullFiber h,Nat.cast_pow,Nat.cast_ofNat]
    rw [fiberSum (S p) (z p)]
    exact pivot _
  have e : (∏ i ∈ A, d i) = ∏ i, if i ∈ A then d i else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [mul_assoc,e,← prod_mul_distrib]
  change (∑ y, ∏ i, f y i) ≤ 2049 * ∏ i, b i
  rw [← mul_prod_erase _ b (mem_univ p),← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right large
    (prod_nonneg fun i hi => le_trans (Nat.cast_nonneg _) (small 0 i hi)))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_prod_erase _ (f y) (mem_univ p)]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (small y))
    (Nat.cast_nonneg _)

theorem averagedEnlarge (h : s ≤ 46) (S : Fin n → Finset Seed) (A : Finset (Fin n))
    (d : Fin n → ℚ) (p : Fin n) (hp : p ∈ A) (pivot : meanBound s (S p) (d p))
    (bound : ∀ i ∈ A.erase p, bounded s (S i) (d i))
    (F : Site → (Fin n → Seed) → ℚ) (G : (Fin n → Seed) → ℚ) (nn : ∀ z, 0 ≤ G z)
    (same : ∀ y x z, keys s x = shifted A y (keys s z) → F y x = G z) :
    (∑ y : Site, ∑ x ∈ Fintype.piFinset S, F y x) ≤
      2049 * (∏ i ∈ A, d i) * ∑ z ∈ Fintype.piFinset (expand S A), G z := by
  let rep := fun z : Fin n → Key s => fun i => restore (z i) (fun _ => false)
  have kr (z : Fin n → Key s) : keys s (rep z) = z := funext fun i => keyRestore (z i) _
  have norm (y : Site) (x : Fin n → Seed) :
      F y x = G (rep ((shiftPerm A y).symm (keys s x))) := by
    apply same
    rw [kr]
    exact ((shiftPerm A y).apply_symm_apply _).symm
  have gs (x z : Fin n → Seed) (eq : keys s x = keys s z) : G x = G z := by
    have e := same 0 (rep (shifted A 0 (keys s x))) x (kr _)
    rw [← e]
    apply same
    rw [kr,eq]
  have row (y : Site) : (∑ x ∈ Fintype.piFinset S, F y x) =
      ∑ z : Fin n → Key s, (∏ i, ((fiber (S i) (shifted A y z i)).card : ℚ)) * G (rep z) := by
    rw [byKeys (s := s) S (F y) (fun x z eq => by rw [norm y x,norm y z,eq]),
      ← (shiftPerm A y (s := s)).sum_comp]
    apply sum_congr rfl
    intro z _
    exact congrArg (_ * ·) (same y (rep (shifted A y z)) (rep z) (by rw [kr,kr]))
  simp_rw [row]
  rw [sum_comm,byKeys _ G gs,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (averagedProduct h S A d p hp pivot bound z) (nn _)

#print axioms averagedEnlarge
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
