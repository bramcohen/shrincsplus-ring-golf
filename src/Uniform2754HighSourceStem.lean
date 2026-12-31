import Uniform2754HighSourceGuardPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket)
theorem siteNarrow (t : ℕ) (ht : t≤44) :
    ((Event.path k x).site t).val < Event.width k * 2^t := by
  rw [←drawSite k _ _ ht,initialPosition]
  exact (Nat.mod_le _ _).trans_lt (initialLimit k _ _)

theorem narrowEdge (y : Ticket) (j : ℕ) (hj : j<44)
    (small : Event.width k * 2^(j+1) ≤ 2049) (b c : Bool)
    (e : step ((Event.path k y).site j) b = step ((Event.path k x).site j) c) :
    (Event.path k y).site j=(Event.path k x).site j := by
  have f := siteNarrow k x j hj.le
  have g := siteNarrow k y j hj.le
  rw [pow_succ,←mul_assoc] at small
  have h := congrArg Fin.val e
  apply Fin.ext
  cases b <;> cases c <;> simp [step] at h <;> omega

theorem narrowFollow (y : Ticket) (t : ℕ) (ht : t≤44)
    (small : Event.width k * 2^t ≤ 2049)
    (e : (Event.path k y).site t=(Event.path k x).site t) : follows k x y t := by
  induction t with
  | zero => intro j h;simpa [show j=0 by omega] using e
  | succ t ih =>
    have p := e
    rw [Path.follows,Path.follows] at p
    have f := narrowEdge k x y t (by omega) small _ _ p
    have r := ih (by omega) (by rw [pow_succ,←mul_assoc] at small;omega) f
    intro j h
    rcases eq_or_lt_of_le h with a|a
    · exact a.symm ▸ e
    exact r j (by omega)

theorem narrowDirect (b : Bucket n) (j : ℕ) (hj : j<44)
    (small : Event.width k * 2^(j+1) ≤ 1024)
    (e : Immediate (Event.tapes k b) (Event.path k x) j) :
    Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j := by
  by_contra miss
  obtain ⟨a,d⟩ := e false
  have r := alternativePair (Event.tapes k b) (Event.path k x)
    (fun q => miss (Or.inl ⟨a,q⟩)) d
  have g := (siteNarrow k (b a) (j+1) hj).trans_le small
  have f := siteNarrow k x j hj.le
  rw [pow_succ,←mul_assoc] at small
  have sib : (Sibling (Event.path k x) j).val < 1024 := by
    unfold Sibling step
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    cases (Event.path k x).dir j <;> simp <;> omega
  change Geometry.same ((Event.path k (b a)).site (j+1)).val
    ((Sibling (Event.path k x) j).val+(1024:ℤ)+0) at r
  unfold Geometry.same at r
  omega
#print axioms narrowDirect
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
