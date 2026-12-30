import Uniform2752InteriorBandPrefix

/-! The forward state agrees at each step. See InteriorSlotState2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def Tracks (I : Inputs) (t : Nat) (A : Forward) (S : State) : Prop :=
  A.state = S ∧ A.state.sel.length = min t 36 ∧
  A.tables = prefixTables I A.state.sel (min t 36)

theorem advance_tracks (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (A : Forward) (S : State) (t : Nat)
    (h : Tracks I t A S)
    (e : perFT K P I D (padded I A t) A.state.sel t = per K P I A.state.sel t) :
    Tracks I (t+1) (advance K P I D A t) (step K P I S t) := by
  obtain ⟨rfl,hl,ht⟩ := h
  simp only [Tracks,advance,step,e,true_and]
  by_cases bound : t ≤ 35
  · have m : min t 36 = t := Nat.min_eq_left (by omega)
    rw [m] at hl ht
    simp only [bound,if_true,List.length_append,List.length_cons,List.length_nil,hl,
      Nat.min_eq_left (show t+1 ≤ 36 by omega),ht,pushTables_eq _ _ _ _ hl,and_self]
  · have m : min t 36 = min (t+1) 36 := by omega
    simp only [bound,if_false,hl,ht,m,and_self]

theorem fold_tracks (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor)
    (e : ∀ (v : Cache.Donors) (t : Nat),
      perF K P I D v t = per K P I (v.take t) t) (t : Nat) :
    Tracks I t ((List.range t).foldl (advance K P I D) emptyForward)
      ((List.range t).foldl (step K P I) ⟨[],[]⟩) := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_append]
    apply advance_tracks _ _ _ _ _ _ t ih
    rw [padded_eq _ _ _ ih.2.2]
    have h := e ((List.range t).foldl (advance K P I D) emptyForward).state.sel t
    rw [List.take_of_length_le (by rw [ih.2.1]; omega)] at h
    exact h

#print axioms advance_tracks
#print axioms fold_tracks
end Uniform2752InteriorBandRates
