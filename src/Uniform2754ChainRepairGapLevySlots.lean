import Uniform2754ChainRepairGapLevyTable
import Uniform2754ChainRepairGapRarePath

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Plan
open Finset _root_.Uniform2754.Levy
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2500000

def generation (R j : ℕ) : Finset Spot :=
  (Icc 0 ((R:ℤ)*size j)).image fun x => (j,x)

theorem add_generation (R j : ℕ) :
    slotsHere R (j+1) = slotsHere R j ∪ generation R j := by
  simp [slotsHere,range_add_one,biUnion_insert,generation,union_comm]

theorem fresh_generation (R j : ℕ) : Disjoint (slotsHere R j) (generation R j) := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz'
  exact (lt_irrefl j) ((slotsMem _).mp hz).1

theorem generation_card (R j : ℕ) : (generation R j).card = R*2^j+1 := by
  rw [generation,card_image_of_injective _ (by intro x y e; exact (Prod.mk.inj e).2),
    Int.card_Icc]
  simp [size]
  rw [show (R:ℤ) * 2^j + 1 = ((R * 2^j + 1 : ℕ) : ℤ) by push_cast; rfl,
    Int.toNat_natCast]

theorem slot_count (R j : ℕ) : (slotsHere R j).card = _root_.Uniform2754.Levy.count R j := by
  induction j with
  | zero => simp [slotsHere,_root_.Uniform2754.Levy.count]
  | succ j ih =>
    rw [add_generation,card_union_of_disjoint (fresh_generation R j),ih,generation_card,
      _root_.Uniform2754.Levy.count]

def score (h : ℕ) (z : Spot) : ℕ := 2^(h-z.1)

theorem table_coeff (R h d j k : ℕ) (hk : k ≤ 73) :
    (table R h d j).getD k 0 =
      (_root_.Uniform2754.Levy.words (slotsHere R j) (score h) radix).coeff k % radix^d := by
  induction j generalizing k with
  | zero =>
    cases k <;> simp [table,trim_eq,slotsHere,_root_.Uniform2754.Levy.words,Polynomial.coeff_one]
  | succ j ih =>
    rw [table_step R h d j k hk,add_generation,← generation_card]
    refine addClass_eq _ _ _ _ _ (fresh_generation R j) ?_ (fun i hi => ih i (hi.trans hk))
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    rfl

theorem high_eq (R h d D k : ℕ) (hd : d ≤ D) (hk : k ≤ 73) (hc : check R h = true) :
    (((slotsHere R h).powersetCard k).filter fun S => d ≤ ∑ z ∈ S, score h z).card =
      high R h d (table R h D h) k := by
  have ok := check_read hc hk
  rw [high_count _ _ radix _ _ (by decide +kernel) (by rwa [slot_count]),
    slot_count,high,binom_eq,trim_eq,table_coeff R h D h k hk,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hd)]

#print axioms high_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Plan
