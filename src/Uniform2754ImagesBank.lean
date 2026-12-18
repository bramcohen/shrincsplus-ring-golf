import Uniform2754ImagesRegions
import Alias29ColumnPhysical
namespace Alias29.U2754.Images.Bank
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Shortage Alias29.Shortage.Keys
open Alias29.Shortage.Keys.Family (region addr)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 600

def band (l : ℕ) (q : Query) :=
  if l = 0 then qLow q = 0x3200 else region l q

theorem apart {i j : ℕ} {q : Query} (hi : i ≤ 3) (hj : j ≤ 3)
    (a : band i q) (b : band j q) : i = j := by
  unfold band at a b
  split at a <;> split at b
  · omega
  · obtain ⟨_,b⟩ := b
    rw [if_neg (by omega : j ≠ 0)] at b
    omega
  · obtain ⟨_,a⟩ := a
    rw [if_neg (by omega : i ≠ 0)] at a
    omega
  · obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    rw [if_neg (by omega : i ≠ 0)] at a
    rw [if_neg (by omega : j ≠ 0)] at b
    omega

structure Row (l : ℕ) (A : Type) where
  ask : A ↪ Query
  inside : ∀ a, band l (ask a)

def top (v : Leaves) : Row 0 TopSites where
  ask := {
    toFun := fun j => (below v (tr 3) 9 0 j).query
    inj' := fun i j h => (below_ok v (tr 3) 9 0 (by decide) fits3).1
      (Site.inj (addressOK v i) (addressOK v j) h) }
  inside j := by
    let s := below v (tr 3) 9 0 j
    have t := Site.tag_fields (addressOK v j)
    change (unpackWord s.query.2 0).toNat % 65536 = 0x3200
    rw [Site.query,query_word 1 (by decide) _ (by decide)]
    change (BitVec.ofNat 64 s.tag).toNat % 65536 = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt t.1]
    exact t.2.2

def lower {A : Type} {i : ℕ} (hi : i < 3) (pos : A ↪ ℕ) (limit : ∀ a,pos a < 2^40)
    (v : A → Family.Leaves) : Row (i+1) (A × Block i) where
  ask := {
    toFun := fun a => addr (i+1) (pos a.1) i (v a.1) a.2
    inj' := by
      rintro ⟨a,j⟩ ⟨b,k⟩ e
      have he : Alias29.SearchCost.layer i = i+1 := if_pos hi
      have ab := Family.eq_pos (by omega) (limit a) (limit b) (by omega) (by omega) he
        (by omega) (by omega) he (v a) (v b) j k e
      obtain rfl := pos.injective ab
      exact congrArg (Prod.mk a) (Family.inj (by omega) (limit a) (by omega)
        (by omega) he (v a) e) }
  inside a := by
    have he : Alias29.SearchCost.layer i = i+1 := if_pos hi
    exact Family.mem (by omega) (limit a.1) (by omega) (by omega) he (v a.1) a.2

#print axioms apart
#print axioms top
#print axioms lower
end
end Alias29.U2754.Images.Bank
