import Uniform2754IncompleteD1ParcelGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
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

#print axioms packGroupLe
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
