import RetainRearCatalogue2752
import Uniform2754OrdinaryHistoryDraws

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Finset
open Wide.History2754 (catalogue)
open Wide.History2754.Draws (heights supportedAt)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def band (J j : ℕ) := key j - key J

theorem credit_eq (J : ℕ) (hu : J ≤ 8) (t : Wide.Ticket) :
    t.credit J = t.n - key J := by
  have h : key J + 2 = 2^(9-J) := by
    have a := half_step hu
    have b := half_pos (J+1)
    have c : half J = ((2^(9-J) : ℕ) : ℤ) := by simp [half,_root_.Short2755.Primary.RootGame.Alias29.Geometry.size]
    unfold key
    omega
  rw [Wide.Ticket.credit, ← h]
  omega

def edge (d : Fin 4) (j : ℕ) (hj : j < 8) : Wide.Ticket :=
  ⟨d,j,key j,hj.le⟩

def inside (d : Fin 4) (j : ℕ) (hj : j < 8) : Wide.Ticket :=
  ⟨d,j+1,key j,hj⟩

theorem band_mem (J : ℕ) (hu : J ≤ 8) (d : Fin 4) (v : ℕ) :
    v ∈ heights J (catalogue d J) ∧ 0 < v ↔ ∃ j < J, v = band J j := by
  rw [heights, mem_image]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,pos⟩
    rw [credit_eq J hu] at pos ⊢
    obtain ⟨_,lt,e|⟨j,_,a,e⟩⟩ := (catalogue_iff d J t).mp ht
    · rw [e] at pos ⊢
      exact ⟨t.j,lt.lt_of_ne (by intro h; rw [h] at pos; omega),rfl⟩
    · exact ⟨j,by omega,by rw [e]; rfl⟩
  · rintro ⟨j,hj,rfl⟩
    have h := hj.trans_le hu
    refine ⟨⟨edge d j h,?_,?_⟩,Nat.sub_pos_of_lt (key_anti hj hu)⟩
    · exact (catalogue_iff ..).mpr ⟨rfl,hj.le,Or.inl rfl⟩
    · rw [credit_eq J hu]; rfl

private theorem uniqueKey {j k J : ℕ} (hu : J ≤ 8) (hj : j < J) (hk : k ≤ J)
    (e : key k - key J = band J j) : k = j := by
  have hp := key_anti hj hu
  unfold band at e
  rcases lt_trichotomy k j with h|h|h
  · have := key_anti h (hj.le.trans hu); omega
  · exact h
  · have := key_anti h (hk.trans hu); omega

theorem support_iff (d : Fin 4) (J j : ℕ) (hu : J ≤ 8) (hj : j < J) (t : Wide.Ticket) :
    t ∈ supportedAt J (catalogue d J) (band J j) ↔
      t = edge d j (hj.trans_le hu) ∨ 0 < j ∧ t = inside d j (hj.trans_le hu) := by
  rw [supportedAt, mem_filter, catalogue_iff, credit_eq J hu]
  constructor
  · rintro ⟨⟨hd,lt,e|⟨k,p,a,e⟩⟩,eq⟩
    · rw [e] at eq
      have he := uniqueKey hu hj lt eq
      left
      cases t
      simp_all [edge]
    · rw [e] at eq
      have he : k = j := uniqueKey hu hj (by omega) eq
      right
      cases t
      simp_all [inside]
  · rintro (rfl | ⟨p,rfl⟩)
    · exact ⟨⟨rfl,hj.le,Or.inl rfl⟩,rfl⟩
    · exact ⟨⟨rfl,hj,Or.inr ⟨j,p,rfl,rfl⟩⟩,rfl⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
