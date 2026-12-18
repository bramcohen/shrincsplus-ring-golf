import Uniform2754ChainRimHist
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack





def shortRow (z : LineTriple) : LineTriple := ⟨z.left,z.mid,⟨0,0⟩⟩

def shortTotal (size rows freq q : ℕ) :=
  (List.range size).foldl (fun a j => a + extractBin freq j * (shortRow (asLines rows j)).number q) 0

theorem shortPacked (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1)
    (bins rows size : ℕ) (ok : checkRows u b n x bins rows size = true)
    (q j k l : ℕ) (hq : q≤28) (h : k+l=q) (hj : j≤q) :
    _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.ChainRimPack.scale
      (shortTotal size rows (spectrum bins (radix b.val)) q) (j+cell q l 0) =
    _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.ChainRimPack.scale ((profiles u b n x hn).packed q) (j+cell q l 0) := by
  let p := profiles u b n x hn
  have ah (i : Fin (radix b.val)) :
      extractBin bins i.val < size ∧ matchRow (quickProfile u b.val n (testRank b.val i x))
        (asLines rows (extractBin bins i.val)) = true := by
    have z := List.all_eq_true.mp ok i (List.mem_finRange _)
    simpa [catalogueCheck] using z
  let f : Fin (radix b.val) → Fin size := fun i => ⟨_,(ah i).1⟩
  let cat := fun i : Fin size => shortRow (asLines rows i.val)
  have same (i : Fin (radix b.val)) : shortRow (p.data i)=cat (f i) :=
    congrArg shortRow ((quick_eq u b n x hn i).symm.trans (sameRow _ _ (ah i).2))
  have pop : (∑ _ : Fin (radix b.val), (1:ℕ)) ≤ 2025 := by
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    unfold radix
    split_ifs <;> decide
  have bound (i : Fin (radix b.val)) : (shortRow (p.data i)).size ≤ 620000 := by
    have hs := p.cap i
    simp only [shortRow,_root_.Uniform2754.ChainRimPack.Row.size] at hs ⊢
    omega
  have eq : shortTotal size rows (spectrum bins (radix b.val)) q =
      ∑ i,(shortRow (p.data i)).number q := by
    unfold shortTotal
    rw [rangeFold]
    rw [←sum_fiberwise_of_maps_to (show ∀ i ∈ (univ : Finset (Fin (radix b.val))),
      f i ∈ (univ : Finset (Fin size)) from fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro i _
    rw [frequency bins _ _ f (fun _ => rfl) (by unfold radix;split_ifs <;> decide)]
    have z (a : Fin (radix b.val)) (ha : a ∈ univ.filter fun j => f j=i) :
        (shortRow (p.data a)).number q = (cat i).number q := by rw [same,(mem_filter.mp ha).2]
    rw [sum_congr rfl z,sum_const,smul_eq_mul]
  rw [eq,Profile.packed]
  have A := batch (fun i => shortRow (p.data i)) (fun _ => 1) bound pop hq
    (show k+l+0=q from h) hj
  have B := batch p.data (fun _ => 1) p.cap pop hq (show k+l+0=q from h) hj
  simp only [one_mul,pow_zero,mul_one,shortRow] at A B
  exact A.trans B.symm

