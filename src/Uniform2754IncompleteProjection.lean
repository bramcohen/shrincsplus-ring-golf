import Uniform2754IncompleteProbes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace Invoice
open _root_.Uniform2754.IncompleteRows _root_.Uniform2754.IncompletePhase

private theorem chosen (x : Dy) (l : List Dy) : l.foldl dmin x ∈ x :: l := by
  induction l generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (dmin x y)) with eq | mem
    · rw [eq]; unfold dmin; split <;> simp
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

def reach (s : ℕ → ℕ → Dy) (t i : ℕ) := (reachRow s t i).headD done

private theorem witness (s : ℕ → ℕ → Dy) (t i : ℕ) (f : ℕ → Dy) (j : ℕ)
    {z : Dy} (hz : z ∈ mulGo f j (reachRow s t i)) :
    ∃ k ≤ i, z = dmul (reach s t k) (f (j+i-k+1)) := by
  induction i generalizing j with
  | zero => exact ⟨0,by omega,by simpa [reach,reachRow,mulGo] using hz⟩
  | succ i ih =>
    rw [reachRow,mulGo] at hz
    rcases List.mem_cons.mp hz with eq | mem
    · exact ⟨i+1,le_rfl,by rw [show j+(i+1)-(i+1)+1=j+1 by omega]; exact eq⟩
    obtain ⟨k,l,eq⟩ := ih (j+1) mem
    exact ⟨k,by omega,by rw [show j+(i+1)-k+1=j+1+i-k+1 by omega]; exact eq⟩

theorem minimum (s : ℕ → ℕ → Dy) (t i : ℕ) (f : ℕ → Dy) :
    ∃ k ≤ i, dminList (mulGo f 0 (reachRow s t i)) = dmul (reach s t k) (f (i-k+1)) := by
  obtain ⟨k,hk,eq⟩ := witness s t i f 0 (z:=dminList (mulGo f 0 (reachRow s t i))) (by
    cases i <;> rw [reachRow,mulGo,dminList] <;> exact chosen _ _)
  exact ⟨k,hk,by simpa using eq⟩

variable {k : Fin 3} {H : Ticket → Prop} (W : Windows)
theorem reachBound (b : Bucket n) (e : Exposed k t H) (lo : 4 ≤ n) (hi : n ≤ 28)
    (i : ℕ) (time : t+i ≤ 44) :
    probability (passed k b H t (t+i)) ≤ probability H * value (reach (probe W n) t i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      change _ ≤ probability H * value done
      rw [one,mul_one]
      exact probMono fun _ z => z.1
    | succ i =>
      obtain ⟨j,hj,eq⟩ := minimum (probe W n) t i (probe W n (t+i+1))
      rw [reach,reachRow,List.headD_cons,eq,product,← mul_assoc]
      have z := probeBound W b (passedExposed b e (show t ≤ t+j by omega) (by omega))
        (show t+j ≤ t+i by omega) (by omega) lo hi
      rw [show t+i+1-(t+j)=i-j+1 by omega] at z
      refine le_trans (probMono ?_) (z.trans (mul_le_mul_of_nonneg_right (ih j (by omega) (by omega)) ?_))
      · intro x hx
        exact ⟨⟨hx.1,fun u l r => hx.2 u l (by omega)⟩,hx.2 _ (by omega) (by omega)⟩
      unfold value
      positivity

theorem cutBound (b : Bucket n) (e : Exposed k t H) (lo : 4 ≤ n) (hi : n ≤ 28)
    {B : ℕ} (start : t < B) (stop : B ≤ 44) (y : Site) :
    2049 * atPin k (passed k b H t B) B y ≤ probability H * value (projection W n B t) := by
  obtain ⟨j,hj,eq⟩ := minimum (probe W n) t (B-1-t) (fun h => (1,min 11 h))
  rw [projection,product,eq,product]
  have z := pointAfter (passedExposed b e (show t ≤ t+j by omega) (by omega))
    (show t+j ≤ B by omega) (by omega) y
  have w := z.trans (mul_le_mul_of_nonneg_right (reachBound W b e lo hi j (by omega)) (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (probMono ?_) w) (by norm_num)) ?_
  · intro x hx
    exact ⟨⟨hx.1.1,fun u l r => hx.1.2 u l (by omega)⟩,hx.2⟩
  rw [show B-1-t-j+1=B-(t+j) by omega]
  simp only [value,pow_zero,div_one,Nat.cast_one,Nat.cast_ofNat]
  exact le_of_eq (by ring)

#print axioms cutBound
end Invoice
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
