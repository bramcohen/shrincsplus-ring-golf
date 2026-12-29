import Uniform2752InteriorBandPhysicalPath
import Uniform2752InteriorBandTransport

/-! The initial residue and the suffix code name an actual row
of the reference transport table. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset Uniform2752InteriorBandTransport
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option autoImplicit false

theorem residue_mem {g : Bool} {z : ℤ} (h : initial g z) :
    z.toNat ∈ residues g ∧ (z.toNat : ℤ) = z := by
  cases g <;> simp only [initial,residues,Bool.false_eq_true,if_false,if_true] at *
  · exact ⟨List.mem_map.mpr ⟨z.toNat-1024,List.mem_range.mpr (by omega),by omega⟩,by omega⟩
  exact ⟨List.mem_map.mpr ⟨z.toNat-512,List.mem_range.mpr (by omega),by omega⟩,by omega⟩

theorem row_mem {g : Bool} {z : ℤ} (h : initial g z) (c : Fin 16) (p : Bool) :
    pathRow g z.toNat c.val (g && p) ∈ paths g := by
  refine List.mem_flatMap.mpr ⟨_,(residue_mem h).1,List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr c.isLt,List.mem_map.mpr ⟨g && p,?_,rfl⟩⟩⟩
  cases g <;> cases p <;> simp [alts]

theorem row_at {g : Bool} {z : ℤ} (h : initial g z) (c : Fin 16) (p : Bool)
    (i : ℕ) (hi : i < 4) :
    (colB i z.toNat (c.val % 2^(i+1)) : ℤ) = path z c p (10+i) := by
  rw [colB_eq _ _ _ hi,(residue_mem h).2,path,if_neg (show 10+i ≠ 9 by omega),Nat.add_sub_cancel_left]
  rfl

theorem row_nine {z : ℤ} (h : initial true z) (c : Fin 16) (p : Bool) :
    ((if true && p then alt9 z.toNat else z.toNat : ℕ) : ℤ) = path z c p 9 := by
  cases p
  · exact (residue_mem h).2
  change (alt9 z.toNat : ℤ) = (z-384)%2049
  rw [alt9_eq,(residue_mem h).2]

theorem shift (f : ℕ → ℚ) (n k : ℕ) :
    ∑ i ∈ Ico n (n+k), f i = ∑ i ∈ range k, f (n+i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc,sum_Ico_succ_top (by omega),sum_range_succ,ih]

#print axioms row_at
#print axioms row_mem
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
