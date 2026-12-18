import Uniform2754ChainRimQuick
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




def extractBin (bins i : ℕ) := (bins >>> (11*i))%2048

def asLines (rows i : ℕ) : LineTriple :=
  let block := rows >>> (120*i)
  let read := fun j => (block >>> (20*j)) % 1048576
  ⟨⟨read 0,read 1⟩,⟨read 2,read 3⟩,⟨read 4,read 5⟩⟩

def matchRow (u b : LineTriple) : Bool :=
  u.left.stay == b.left.stay && u.left.follow == b.left.follow &&
  u.mid.stay == b.mid.stay && u.mid.follow == b.mid.follow &&
  u.right.stay == b.right.stay && u.right.follow == b.right.follow

theorem sameRow (u b : LineTriple) (h : matchRow u b = true) : u=b := by
  rcases u with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  rcases b with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  simpa [matchRow,and_assoc] using h

def catalogueCheck (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (bins rows size : ℕ) (i : Fin (radix b.val)) :=
  let j := extractBin bins i.val
  decide (j < size) &&
    matchRow (quickProfile u b.val n (testRank b.val i x)) (asLines rows j)

def spectrum (bins : ℕ) (m : ℕ) : ℕ :=
  (List.range m).foldl (fun a i => a + (1 <<< (11 * extractBin bins i))) 0

def totalRows (size rows freq q : ℕ) :=
  (List.range size).foldl (fun a j => a + extractBin freq j * (asLines rows j).number q) 0

theorem rangeFold (m : ℕ) (f : ℕ → ℕ) :
    (List.range m).foldl (fun a i => a+f i) 0 = ∑ i : Fin m,f i.val := by
  rw [Fin.sum_univ_eq_sum_range f m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.foldl_append,ih,Finset.sum_range_succ]
    rfl

theorem frequency (bins m size : ℕ) (idx : Fin m → Fin size)
    (hi : ∀ i,(idx i).val = extractBin bins i.val) (hm : m < 2048) (j : Fin size) :
    extractBin (spectrum bins m) j.val =
      (univ.filter (fun i => idx i=j)).card := by
  let P : ℕ[X] := ∑ i, Polynomial.X ^ (idx i).val
  have h : P.eval 1 < 2048 := by simpa [P,eval_finsetSum] using hm
  have e : spectrum bins m = P.eval 2048 := by
    unfold spectrum
    rw [rangeFold]
    simp only [P,eval_finsetSum,eval_pow,eval_X,hi,Nat.shiftLeft_eq,one_mul,pow_mul,
      show (2:ℕ)^11=2048 by decide]
  have z := _root_.Uniform2754.Small.Packed.polynomial_limb P 2048 h j.val
  rw [extractBin,e,Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^11=2048 by decide]
  rw [show P.eval 2048 / 2048 ^ j.val % 2048 = P.coeff j.val from z]
  simp only [P,finsetSum_coeff,coeff_X_pow,Fin.val_inj]
  simp [eq_comm]

def checkRows (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (bins rows size : ℕ) :=
  (List.finRange (radix b.val)).all (catalogueCheck u b n x bins rows size)

theorem certifiedRows (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1)
    (bins rows size : ℕ) (ok : checkRows u b n x bins rows size = true) (q : ℕ) :
    (profiles u b n x hn).packed q =
      totalRows size rows (spectrum bins (radix b.val)) q := by
  have h (i : Fin (radix b.val)) :
      extractBin bins i.val < size ∧ matchRow (quickProfile u b.val n (testRank b.val i x))
        (asLines rows (extractBin bins i.val)) = true := by
    have z := List.all_eq_true.mp ok i (List.mem_finRange _)
    simpa [catalogueCheck] using z
  let f : Fin (radix b.val) → Fin size := fun i => ⟨_,(h i).1⟩
  unfold totalRows
  rw [rangeFold]
  exact Profile.group _ q f (fun i => asLines rows i.val)
    (fun i => (quick_eq u b n x hn i).symm.trans (sameRow _ _ (h i).2))
    (fun i => extractBin (spectrum bins (radix b.val)) i.val)
    (frequency _ _ _ _ (fun _ => rfl) (by unfold radix;split_ifs <;> decide))

