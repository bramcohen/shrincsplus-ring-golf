import Uniform2754IncompletePrefixDrop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {s : Finset Spot} {a : Fin q} {T : Finset (Fin q)} {p : Fin q → Spot → ℚ}

def restrictedBill (p : Fin q → Spot → ℚ) (T : Finset (Fin q)) (s : Finset Spot) :=
  ∑ b ∈ choices T s, fee p b

theorem fixedFee (nn : ∀ i z, 0 ≤ p i z) (z : ↥s) (a : Fin q) (T : Finset (Fin q)) :
    ∑ b ∈ (choices T s).filter (fun b => b z = a), fee p b ≤
      p a z.val * restrictedBill p (T.erase a) (s.erase z.val) := by
  let A := (choices T s).filter (fun b => b z = a)
  let drop (b : ↥s ↪ Fin q) := (skip s z.val).trans b
  have inj : Set.InjOn drop ↑A := by
    intro b mb e me eq
    apply DFunLike.ext
    intro x
    by_cases hx : x = z
    · subst x
      exact (mem_filter.mp mb).2.trans (mem_filter.mp me).2.symm
    let y : ↥(s.erase z.val) :=
      ⟨x.val,mem_erase.mpr ⟨fun h => hx (Subtype.ext h),x.property⟩⟩
    exact DFunLike.congr_fun eq y
  have sub : A.image drop ⊆ choices (T.erase a) (s.erase z.val) := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact dropChoice (mem_filter.mp hu).1 z (mem_filter.mp hu).2
  unfold restrictedBill
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (f:=fee p) (fun _ _ _ => prod_nonneg fun _ _ => nn _ _)) (nn _ _))
  rw [sum_image inj,mul_sum]
  apply sum_le_sum
  intro b hb
  rw [dropFee p b z,(mem_filter.mp hb).2]
#print axioms fixedFee
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
