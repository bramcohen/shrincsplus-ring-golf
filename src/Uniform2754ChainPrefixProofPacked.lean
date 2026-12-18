import Alias29ContactsPairPack
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed


namespace Packed
open _root_.Alias29.Radix

def fraction (D : ℕ) (v : Bool → ℕ) : Half := ((v false:ℚ)/D,(v true:ℚ)/D)

theorem tickets (D : ℕ) (h : 0<D) (ρ : Fin n → Bool → ℕ) (F : ℕ → ℕ → ℚ) :
    (∑ p : Pick (Fin n), (ticks ρ p:ℚ) /
      (D:ℚ)^(load p false+load p true) * F (load p false) (load p true)) =
    schedule (List.ofFn (fun i => fraction D (ρ i))) F 0 0 := by
  induction n generalizing F with
  | zero => simp [ticks,load,schedule]
  | succ n ih =>
    have hw (d : Option Bool) (p : Pick (Fin n)) :
        ticks ρ (Fin.cons d p) =
          multipliers ρ 0 d * ticks (fun i => ρ i.succ) p := by
      simp [ticks,Fin.prod_univ_succ,multipliers]
    rw [List.ofFn_succ,schedule,←ih (fun i => ρ i.succ),←Equiv.sum_comp (separate n).symm,
      Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro p _
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp only [separate,Equiv.coe_fn_symm_mk,hw,headLoad,visit,fraction]
    simp [multipliers,pow_add]
    <;> field_simp
    <;> ring

def dot (q D R Z : ℕ) (F : ℕ → ℕ → ℚ) :=
  ∑ i ∈ range ((q+1)^2), let a := i%(q+1); let l := i/(q+1)
    (unpack R Z i:ℚ) / (D:ℚ)^(a+l) * F a l

theorem dotEq (D : ℕ) (h : 0<D) (ρ : Fin n → Bool → ℕ) (F : ℕ → ℕ → ℚ)
    (q R : ℕ) (hq : n ≤ q) (cap : (∏ i, (1+ρ i false+ρ i true)) < R) :
    schedule (List.ofFn (fun i => fraction D (ρ i))) F 0 0 =
      dot q D R (code ρ q R) F := by
  have small : pack 1 (ticks ρ) (address q) < R := by simpa [packCode,code] using cap
  let G (i : ℕ) := F (i%(q+1)) (i/(q+1)) / (D:ℚ)^(i%(q+1)+i/(q+1))
  have lt : Fintype.card (Fin n) ≤ q := by simpa
  have e := unpackWeighted R _ _ _ (addrMax q lt) small G
  rw [←tickets D h, dot,←packCode]
  refine Eq.trans ?_ (e.trans ?_)
  · apply sum_congr rfl
    intro p _
    have a : load p false < q+1 := Nat.lt_succ_of_le ((loadMax p false).trans lt)
    simp only [G,address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
      Nat.add_mul_div_left _ _ (by omega : 0<q+1),Nat.div_eq_of_lt a,zero_add]
    ring
  apply sum_congr rfl
  intro i _
  unfold G
  ring

#print axioms dotEq
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
