import Uniform2754OrdinaryHistoryProbePoolIdle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def suffixBit {n : ℕ} (t : ℕ) (z : Fin n → Bool) (i : ℕ) :=
  if h : i-t < n then z ⟨i-t,h⟩ else false

variable {n t : ℕ} (w : Path)

def follows (t : ℕ) : Finset Center.Word := univ.filter fun x => Rim.along x w (t+1)

def project (t : ℕ) (z : Fin n → Bool) :=
  (suffixBit t z t,extendBits w t (suffixBit t z))

theorem bitProject (lo : 36 ≤ t) (size : t+n=44)
    (z : Fin n → Bool) (i : Fin n) :
    (if i.val=0 then (project w t z).1 else Rim.turn (project w t z).2 (t+i.val)) = z i := by
  unfold project
  simp only
  by_cases g : i.val=0
  · rw [if_pos g,suffixBit,dif_pos (by omega)]
    exact congrArg z (Fin.ext (by simp [g]))
  rw [if_neg g,extended _ (by omega) (by omega),if_neg (by omega),
    suffixBit,dif_pos (by omega)]
  exact congrArg z (Fin.ext (by simp))

theorem projectSum (lo : 36 ≤ t) (hi : t < 44) (size : t+n=44)
    (g : Bool × Center.Word → ℚ) :
    (∑ z : Fin n → Bool,g (project w t z)) =
      ∑ r ∈ univ ×ˢ follows w t,g r := by
  apply sum_bij (fun z _ => project w t z)
  · intro z _
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,extendsThrough _ w t hi⟩⟩
  · intro x _ y _ e
    funext i
    exact (bitProject w lo size x i).symm.trans (by rw [e,bitProject w lo size y i])
  · rintro ⟨b,v⟩ h
    have pass : Rim.along v w (t+1) := (mem_filter.mp (mem_product.mp h).2).2
    let z : Fin n → Bool := fun i => if i.val=0 then b else Rim.turn v (t+i.val)
    refine ⟨z,mem_univ _,Prod.ext ?_ ?_⟩
    · simp [project,suffixBit,z,show 0<n by omega]
    funext i
    change (if 36+i.val ≤ t then w.dir (36+i.val) else suffixBit t z (36+i.val)) = v i
    have e : Rim.turn v (36+i.val)=v i := by simp [Rim.turn,i.isLt]
    split
    · exact (pass _ (by omega) (by omega)).symm.trans e
    rw [suffixBit,dif_pos (by omega)]
    change (if 36+i.val-t=0 then b else Rim.turn v (t+(36+i.val-t)))=v i
    rw [if_neg (by omega),Nat.add_sub_of_le (by omega),e]
  · exact fun _ _ => rfl

#print axioms projectSum
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
