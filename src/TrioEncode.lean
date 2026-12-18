import TrioLabels
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
noncomputable section

theorem components {x y a b n : ℕ} (ha : a<n) (hb : b<n)
    (eq : x*n+a = y*n+b) : x=y ∧ a=b := by
  have h : x=y := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · have b := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at b
      omega
    · have b := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at b
      omega
  subst y
  exact ⟨rfl,Nat.add_left_cancel eq⟩

theorem recoverBits (p q : Phys) (r : ℕ)
    (eq : bits (U:=16) p r = bits (U:=16) q r) :
    ∀ j < r, label (U:=16) p j = label (U:=16) q j := by
  induction r with
  | zero => intro j hj; omega
  | succ r ih =>
    rw [bits,bits] at eq
    obtain ⟨e,h⟩ := components (RootPrice.fits (U:=16) p r) (RootPrice.fits (U:=16) q r) eq
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with a|a
    · exact ih e j a
    · rwa [a]

theorem rawBound (p : Phys) : bits (U:=16) p 14 < 2^44 := by
  have h := bitsBound (U:=16) p 14
  rw [(sizes.2.2 16 (by simp)).2.1] at h
  exact h

abbrev Wire := Fin (16*2^44)
def encode (p : Phys) : Wire :=
  ⟨p.1.val*2^44+bits (U:=16) p 14,by have := rawBound p; omega⟩

theorem origin (p : Phys) : (encode p).val/2^44 = p.1.val := by
  have h := rawBound p
  change (p.1.val*2^44+bits (U:=16) p 14)/2^44 = _
  omega

theorem encodeInj : Function.Injective encode := by
  intro p q h
  obtain ⟨e,a⟩ := components (rawBound p) (rawBound q)
    (show p.1.val*2^44+bits (U:=16) p 14=q.1.val*2^44+bits (U:=16) q 14 from congrArg Fin.val h)
  apply Prod.ext (Fin.ext e)
  funext s
  have v := recoverBits p q 14 a (physical 16 s) ((Rank.inverse 16 s).2.2 s.isLt)
  unfold RootPrice.label at v
  rw [(Rank.inverse 16 s).2.1] at v
  simp only [dif_pos s.isLt] at v
  exact Fin.ext v

def labels : Phys ≃ Wire := Equiv.ofBijective encode
  ((Fintype.bijective_iff_injective_and_card encode).mpr
    ⟨encodeInj,by rw [Trio.card,Fintype.card_fin]; decide⟩)

def underlying (p : Path) : Phys := (⟨p.1.val%16,by omega⟩,p.2)
def wire (p : Path) := encode (underlying p)
theorem aliasLaw (f : Wire → ℚ) : umean Path (fun p => f (wire p)) = umean Wire f := by
  have ve (p : Phys) (a : Fin 4) : underlying (variant p a) = p := by
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change (p.1.val + 16*a.val)%16 = p.1.val
    omega
  rw [←umean_equiv relabel,umean_prod]
  change umean Phys (fun p => umean (Fin 4) (fun a => f (encode (underlying (variant p a))))) = _
  simp_rw [ve,umean_const]
  exact Terminal.average labels f

#print axioms encodeInj
#print axioms aliasLaw
end
end Short2755.Primary.Trio.Joint
