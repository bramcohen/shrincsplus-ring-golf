import HonestQuerySplit
import Mathlib.Logic.Equiv.Fin.Basic
import Uniform2752TopKey

/-! Reads for an HT3 join from a common table of 256-bit answers. An
address pool is reserved for this join. Its high bits and every answer
outside the pool can guide list selection. The low bits at the reserved
addresses are then uniform. Pools of different joins may overlap. -/

namespace Uniform2752
open Alias29.Contest ShrincsGolfCandidate.Match Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Low bits for one match test. The upper bound permits using all
bits. The 119- and 120-bit formats leave the upper words available. -/
structure Pool (X : Type) where
  width : ℕ
  wide : 119 ≤ width
  fits : width ≤ 256
  count : ℕ
  addr : Fin count ↪ X

namespace Pool
variable {X : Type} (p : Pool X)

abbrev High := Fin (2 ^ (256 - p.width))
abbrev Low := Fin (2 ^ p.width)
abbrev View := Outside p.addr × (Fin p.count → p.High)

def view (g : X → BitVec 256) : p.View :=
  (fun x => g x.val, fun a => ((g (p.addr a)).extractLsb' p.width (256 - p.width)).toFin)

def low (g : X → BitVec 256) (a : Fin p.count) : p.Low :=
  ((g (p.addr a)).extractLsb' 0 p.width).toFin

theorem low_val (g : X → BitVec 256) (a : Fin p.count) :
    (p.low g a).val = (g (p.addr a)).toNat % 2^p.width := by
  change ((g (p.addr a)).extractLsb' 0 p.width).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private def parts : BitVec 256 ≃ p.High × p.Low :=
  let bits : BitVec 256 ≃ Fin (2^256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  let size : 2^256 = 2^(256-p.width) * 2^p.width := by
    rw [← pow_add, Nat.sub_add_cancel p.fits]
  (bits.trans (finCongr size)).trans finProdFinEquiv.symm

private theorem parts_apply (x : BitVec 256) :
    p.parts x = ((x.extractLsb' p.width (256 - p.width)).toFin,
      (x.extractLsb' 0 p.width).toFin) := by
  apply Prod.ext <;> apply Fin.ext
  · change x.toNat / 2^p.width = (x.extractLsb' p.width (256 - p.width)).toNat
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel p.fits]
    exact x.isLt
  · change x.toNat % 2^p.width = (x.extractLsb' 0 p.width).toNat
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

def split : (X → BitVec 256) ≃ p.View × (Fin p.count → p.Low) :=
  let word := ((Equiv.refl (Fin p.count)).arrowCongr p.parts).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ => p.High) (fun _ => p.Low))
  ((splitQueries p.addr).trans (Equiv.prodCongr (Equiv.refl _) word)).trans
    (Equiv.prodAssoc _ _ _).symm

theorem split_apply (g : X → BitVec 256) : p.split g = (p.view g, p.low g) := by
  change ((fun x : {v : X // v ∉ Set.range p.addr} => g x.val, fun a => (p.parts (g (p.addr a))).1),
    fun a => (p.parts (g (p.addr a))).2) = _
  simp only [parts_apply, view]
  rfl

theorem range_le : 2^119 ≤ 2^p.width := Nat.pow_le_pow_right (by decide) p.wide

end Pool

namespace Top
variable {X : Type} [Fintype X] {i : Site}

structure Reads (X : Type) (i : Site) where
  pool : Pool X
  k : ℕ
  maximum : k ≤ 4*(spec i).child
  loc : pool.View → Fin k ↪ Fin pool.count
  left : pool.View → Finset (Fin k)
  right : pool.View → Finset (Fin k)

variable (r : Reads X i)

def Reads.draw : Draw (X → BitVec 256) i where
  N := 2^r.pool.width
  wide := r.pool.range_le
  addresses := r.pool.count
  k := r.k
  maximum := r.maximum
  Prefix := r.pool.View
  finite := inferInstance
  inhabited := inferInstance
  split := r.pool.split
  loc := r.loc
  left := r.left
  right := r.right

theorem Reads.ready (g : X → BitVec 256) :
    r.draw.ready g ↔
      let v := r.pool.view g
      Disjoint (r.left v) (r.right v) ∧
        (spec i).child ≤ #(r.left v) ∧ (spec i).child ≤ #(r.right v) := by
  dsimp only [Draw.ready, draw]
  rw [Pool.split_apply]

/-- Full low values, before reduction, are used for the twin test. -/
theorem Reads.matches (g : X → BitVec 256) :
    r.draw.matchesKept g =
      let v := r.pool.view g
      cntU (residue (schedule i).1.1) univ (r.left v) (r.right v)
        (fun j => r.pool.low g (r.loc v j)) := by
  dsimp only [Draw.matchesKept, draw]
  rw [Pool.split_apply]

#print axioms Pool.split_apply
#print axioms Reads.matches
end Top
end
end Uniform2752
