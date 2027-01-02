import SignLogCapMomentHTFrameBudgetLayout2752
import SignLogUpperRootLists2752

/-! Discovery counts on the priced prefixes of the physical catalogue.
See docs/reduction/SharedResidueCutoffSupply2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolfCandidate.Match (disc newp tauH lt_tauH)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LowerFrames (count)
open Alias29.U2752.LogHeap (modulus)
open Alias29.U2752.LogHeap.Logical.Upper (Line line shade agrees agrees_eq tipDec tip_modulus)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (labelDec label_mod)
open Uniform2752.GiveUp.LogRows.Orders (Label Root)
open Uniform2752.Salt (Tape reach left right same)
noncomputable section
set_option autoImplicit false

private theorem disc_map_labels {V R : Type} (f : V → R) (r : R → R → Bool)
    (xs ys : List V) (s : ℕ) :
    disc r (xs.map f) (ys.map f) s =
      (disc (fun x y => r (f x) (f y)) xs ys s).map (Prod.map f f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [disc,List.map_append,ih]
    congr 1
    unfold newp
    split_ifs
    · rw [List.getElem?_map]
      cases xs[s / 2]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,← List.map_take,List.filter_map,List.map_map]
        rfl
    · rw [List.getElem?_map]
      cases ys[s / 2]? with
      | none => rfl
      | some y =>
        simp only [Option.map_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,← List.map_take,List.filter_map,List.map_map]
        rfl

/-- The finite residue used for a label in its parent's comparisons. -/
def shadeFin (m : ℕ) (hm : 0 < m) (x : Label) : Fin m :=
  ⟨shade m x,Nat.mod_lt _ hm⟩

theorem labelDec_shadeFin (m : ℕ) (hm : 0 < m) (a : BitVec 256) :
    shadeFin m hm (labelDec a) = resMod m hm a := by
  apply Fin.ext
  change (labelDec a).val % 2^120 % m = a.toNat % 2^120 % m
  rw [label_mod]

theorem tipDec_shadeFin (l : Layer) (j : ℕ) (lo : count l / 2 ≤ j) (hi : j < count l)
    (hm : 0 < modulus l (j/2)) (a : BitVec 256) :
    shadeFin (modulus l (j/2)) hm (tipDec l a) = resMod (modulus l (j/2)) hm a := by
  apply Fin.ext
  change shade (modulus l (j/2)) (tipDec l a) =
    a.toNat % 2^120 % modulus l (j/2)
  simp [shade,tip_modulus l j lo hi]

/-- Pointwise final answers identify the projected old catalogue list.
The same statement applies to either side of the tape. -/
theorem catalogue_side_projection {C m : ℕ} (hm : 0 < m) [Nonempty (Fin m)]
    (xs : List Label) (room : C ≤ xs.length) (rho : Tape C (Fin m))
    (side : Fin C → Fin C ⊕ Fin C) (answers : Fin C → BitVec 256)
    (stored : ∀ (k : Fin C),
      shadeFin m hm (xs[k.val]'(k.isLt.trans_le room)) = resMod m hm (answers k))
    (tape : ∀ k, rho (side k) = resMod m hm (answers k)) :
    ((xs.take C).map (shadeFin m hm)) = (List.range C).map (Uniform2752.Salt.row rho side) := by
  apply List.ext_getElem (by simp [Nat.min_eq_left room])
  intro k hx _
  have hk : k < C := by simpa [Nat.min_eq_left room] using hx
  rw [List.getElem_map,List.getElem_take,List.getElem_map,List.getElem_range]
  rw [stored ⟨k,hk⟩]
  simp [Uniform2752.Salt.row,hk,tape]

/-- Every cutoff inside the priced square sees the same number of discoveries
as the corresponding residue tape. -/
theorem catalogue_disc_length (l : Layer) (M : ℕ → List Label) (j C : ℕ)
    (hm : 0 < modulus l j) (small : modulus l j ≤ 512) [Nonempty (Fin (modulus l j))]
    (rho : Tape C (Fin (modulus l j)))
    (hleft : ((M (2*j)).take C).map (shadeFin (modulus l j) hm) = left rho)
    (hright : ((M (2*j+1)).take C).map (shadeFin (modulus l j) hm) = right rho)
    {t : ℕ} (inside : t ≤ 2*C) :
    ((line l M j).past t).length = (disc same (left rho) (right rho) t).length := by
  let q : Root := ⟨M (2*j),M (2*j+1),agrees (modulus l j)⟩
  change (disc q.agree q.left q.right t).length = _
  rw [← q.square C t inside,← hleft,← hright,disc_map_labels,List.length_map]
  have compat : q.agree =
      fun x y => same (shadeFin (modulus l j) hm x) (shadeFin (modulus l j) hm y) := by
    change agrees (modulus l j) = _
    rw [agrees_eq _ hm small]
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [Uniform2752.GiveUp.LogRows.Orders.UpperModel.agreeAt,same,
      decide_eq_true_eq,Fin.ext_iff,shadeFin,shade]
  change (disc q.agree ((M (2*j)).take C) ((M (2*j+1)).take C) t).length = _
  rw [compat]

theorem reach_supplies {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {C T : ℕ} (rho : Tape C R)
    (supply : T ≤ (disc same (left rho) (right rho) (2*C)).length) :
    reach rho T ≤ 2*C ∧ T ≤ (disc same (left rho) (right rho) (reach rho T)).length := by
  have hl : (left rho).length = C := by simp [left]
  have hr : (right rho).length = C := by simp [right]
  have bound : reach rho T ≤ 2*C := by
    have h := Uniform2754.Calls.stop_bound same (left rho) (right rho) T
    rw [hl,hr] at h
    unfold reach
    omega
  refine ⟨bound,?_⟩
  rcases bound.eq_or_lt with endEq | beforeEnd
  · rw [endEq]
    exact supply
  · by_contra! short
    have within : reach rho T < (left rho).length + (right rho).length := by
      rw [hl,hr]
      omega
    exact (Nat.lt_irrefl (reach rho T))
      ((lt_tauH same (left rho) (right rho) T (reach rho T)).mpr ⟨within,short⟩)

/-- Supply the installed frame's catalogue cutoff once the old prefixes
match the residue tape and the full old square supplies the demand. -/
theorem catalogue_reach_supplies (l : Layer) (M : ℕ → List Label) (j C T : ℕ)
    (hm : 0 < modulus l j) (small : modulus l j ≤ 512) [Nonempty (Fin (modulus l j))]
    (rho : Tape C (Fin (modulus l j)))
    (hleft : ((M (2*j)).take C).map (shadeFin (modulus l j) hm) = left rho)
    (hright : ((M (2*j+1)).take C).map (shadeFin (modulus l j) hm) = right rho)
    (supply : T ≤ (disc same (left rho) (right rho) (2*C)).length) :
    T ≤ ((line l M j).past (reach rho T)).length := by
  obtain ⟨inside,enough⟩ := reach_supplies rho supply
  rw [catalogue_disc_length l M j C hm small rho hleft hright inside]
  exact enough

#print axioms catalogue_reach_supplies
end
end Alias29.U2752.LogCap.Price
