import Uniform2754IncompleteD1Parcel
import Uniform2754IncompleteD1RowCeiling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit Below)
open _root_.Uniform2754.D1.Fresh (rowCeil rowCeilSum)
set_option Elab.async false

def parcelWord (xs : List Parcel) := (xs.map fun p => p.factor * p.word).sum
def parcelWeight (xs : List Parcel) := (xs.map Parcel.factor).sum

theorem parcelSumGet {α : Type} [AddCommMonoid α] (xs : List Parcel) (f : Parcel → α) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  calc
    _ = ((List.ofFn xs.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl

theorem parcelRound {w n k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (xs : List Parcel) (src : ∀ p ∈ xs, Below w B p.word)
    (room : parcelWeight xs * B + (2^s-1) < 2^(k+s)) (i : ℕ) (hi : i < n) :
    (∑ j : Fin xs.length, (xs.get j).factor * digit w i (xs.get j).word) ≤
      2^s * digit w i (rowCeil w n k s (parcelWord xs)) := by
  rw [parcelWeight,parcelSumGet] at room
  rw [parcelWord,parcelSumGet]
  exact rowCeilSum hw hk univ (fun j => (xs.get j).factor) (fun j => (xs.get j).word)
    (fun j _ => src _ (List.get_mem xs j)) room i hi

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit Below)
open _root_.Uniform2754.D1.Fresh (rowCeil)
set_option Elab.async false

theorem parcelBill {w k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (phase : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) (dest : State) (a : ℕ)
    (xs : List Parcel) (same : ∀ p ∈ xs, p.dest = dest ∧ p.active = a)
    (src : ∀ p ∈ xs, Below w B p.word)
    (room : parcelWeight xs * B + (2^s-1) < 2^(k+s)) :
    let ms := maskDict phase a
    (xs.map (Parcel.value phase w f)).sum ≤ (2:ℚ)^s *
      rowValue phase w f dest a (rowCeil w ms.length k s (parcelWord xs)) := by
  let ms := maskDict phase a
  let price := fun i => f (masked dest (ms.getD i {}))
  have eq (j : Fin xs.length) : Parcel.value phase w f (xs.get j) =
      ∑ i ∈ range ms.length,
        (↑((xs.get j).factor * digit w i (xs.get j).word) : ℚ) * price i := by
    obtain ⟨hd,ha⟩ := same _ (List.get_mem xs j)
    simp only [Parcel.value,hd,ha,rowValue,ms,price,mul_sum,Nat.cast_mul,mul_assoc]
  dsimp only [rowValue]
  rw [parcelSumGet,sum_congr rfl (fun j _ => eq j),sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←sum_mul,←Nat.cast_sum,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  have bound := parcelRound hw hk xs src room i (mem_range.mp hi)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.cast_le (α := ℚ)).mpr bound

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def parcelKey (p : Parcel) : ℕ :=
  let s := p.dest
  (((((s.group * 32 + s.flags) * 2 + s.pending.toNat) * 32 + s.count) *
    32 + s.center) * 8 + p.active)

def addParcel (p : Parcel) : List (List Parcel) → List (List Parcel)
  | [] => [[p]]
  | [] :: rest => [p] :: rest
  | (q :: qs) :: rest =>
    if parcelKey p = parcelKey q then (p :: q :: qs) :: rest
    else [p] :: (q :: qs) :: rest

-- Structural recursion keeps grouping reducible in kernel checks.
def parcelRadix : ℕ → List Parcel → List Parcel
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [p] => [p]
  | n+1, p :: q :: tail =>
    let xs := p :: q :: tail
    let test := fun x => (parcelKey x).testBit n
    parcelRadix n (xs.filter test) ++ parcelRadix n (xs.filter fun x => !test x)

theorem parcelRadixPerm (n : ℕ) (xs : List Parcel) : (parcelRadix n xs).Perm xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] => rfl
    | [_] => rfl
    | p :: q :: tail =>
      rw [parcelRadix]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def groupParcels (xs : List Parcel) :=
  (parcelRadix 22 xs).foldr addParcel []

theorem flattenAddParcel (p : Parcel) (ys : List (List Parcel)) :
    (addParcel p ys).flatten = p :: ys.flatten := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    cases y with
    | nil => rfl
    | cons q qs => rw [addParcel]; split <;> rfl

theorem flattenParcels (xs : List Parcel) :
    (xs.foldr addParcel []).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.foldr_cons,flattenAddParcel,ih]

theorem groupPerm (xs : List Parcel) : (groupParcels xs).flatten.Perm xs := by
  rw [groupParcels,flattenParcels]
  exact parcelRadixPerm _ _

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (Below)
open _root_.Uniform2754.D1.Fresh (rowCeil)
set_option Elab.async false

structure PackedRow where
  state : State
  active : ℕ
  word : ℕ

def PackedRow.value (phase w : ℕ) (f : State → ℚ) (r : PackedRow) :=
  rowValue phase w f r.state r.active r.word

def groupOK (k s B : ℕ) : List Parcel → Bool
  | [] => false
  | p :: ps =>
    ps.all (fun q => decide (q.dest = p.dest ∧ q.active = p.active)) &&
    decide (parcelWeight (p :: ps) * B + (2^s-1) < 2^(k+s))

def packGroup (phase w k s : ℕ) : List Parcel → PackedRow
  | [] => ⟨⟨0,0,false,0,0,{}⟩,0,0⟩
  | p :: ps => ⟨p.dest,p.active,
      rowCeil w (maskDict phase p.active).length k s (parcelWord (p :: ps))⟩

theorem packGroupLe {w k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (phase : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z)
    (xs : List Parcel) (src : ∀ p ∈ xs, Below w B p.word)
    (ok : groupOK k s B xs = true) :
    (xs.map (Parcel.value phase w f)).sum ≤
      (2:ℚ)^s * PackedRow.value phase w f (packGroup phase w k s xs) := by
  cases xs with
  | nil => contradiction
  | cons p ps =>
    rw [groupOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine parcelBill hw hk phase f nn p.dest p.active (p :: ps) ?_ src ok.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact ⟨rfl,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp ok.1 _ hm)

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
