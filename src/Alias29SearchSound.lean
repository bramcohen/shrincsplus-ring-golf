import Alias29Scan
import Alias29PortJoint

/-! Semantic meaning of the generated tables on the finite random trees. -/
namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
noncomputable section

theorem cap_eq (t : Shape) : (fromShape t).cap = t.cap := by cases t <;> rfl

theorem table_sound {z : ℝ} {zn : ℕ} (hz : 1 ≤ z) (hzn : z*S ≤ zn)
    {s : Shape} {a : List ℕ} (t : Bound zn s a)
    (hb : BalAt merkleNodeOf rsd (fromShape s)) :
    Tb a ∧ Bd merkleNodeOf rsd z (fromShape s) a := by
  induction t with
  | tip r =>
    have e (j : ℕ) (hj : j ≤ r) : (List.replicate (r+1) S).getD j 0 = S := by
      rw [← List.getElem_eq_getD (h:=by rw [List.length_replicate];omega),
        List.getElem_replicate]
    refine ⟨⟨?_,e 0 (by omega)⟩,?_⟩
    · intro j hj
      rw [List.length_replicate] at hj
      rw [e _ (by omega),e _ (by omega)]
    · intro j hj
      change j ≤ r at hj
      rw [fromShape,Mo_tip,e j hj,div_self S_pos.ne']
  | @node l r a b v k n c _ _ lc rc ok ihl ihr =>
    rw [fromShape] at hb
    obtain ⟨la,ld⟩ := ihl hb.2.1
    obtain ⟨ra,rd⟩ := ihr hb.2.2
    obtain ⟨⟨ca,cb⟩,mon,g,h⟩ := full_ok hz hzn la.1 ra.1 la.2 ra.2 ok.1
    refine ⟨⟨mon,g⟩,?_⟩
    intro j hj
    change j ≤ n at hj
    refine (join_rhs hz la.1 ra.1 ca cb k n j _ _ hb.1 ?_ ?_ ld rd).trans
      (h j (lt_of_le_of_lt hj ok.2))
    · rw [cap_eq,cap_eq,lc,rc]
    · rw [cap_eq,lc]

def z (i : ℕ) := Signing.rate (budget i)
theorem z_band (i : ℕ) :
    1 ≤ z i ∧ z i*S ≤ high i ∧ ((high i-24 : ℕ) : ℝ) ≤ z i*S := by
  refine ⟨zR_one _,?_⟩
  unfold z budget high
  split
  · exact zK_rate
  · exact zS_rate

theorem top_sound {i R : ℕ} (h : Tables i R) (hi : i < 8) (top : index i=3) :
    Mo merkleNodeOf rsd (z i) (tr (index i)) 1 ≤ (R:ℝ)/S := by
  obtain ⟨l,r,k,c,a,b,eq,hl,hr,tl,tt,root⟩ := h
  obtain ⟨hz,hn,_⟩ := z_band i
  have hb := bal (index i) (by omega)
  rw [tr,eq] at hb ⊢
  simp only at hb ⊢
  obtain ⟨la,ld⟩ := table_sound hz hn tl hb.2.1
  obtain ⟨ra,rd⟩ := table_sound hz hn tt hb.2.2
  rw [rootOK,if_pos top] at root
  obtain ⟨⟨ca,cb⟩,hR⟩ := rt_ok hz hn la ra root
  exact (join_rhs hz la.1 ra.1 ca cb k _ 1 _ _ hb.1
    (by rw [cap_eq,cap_eq,hl,hr]) (by rw [cap_eq,hl]) ld rd).trans hR

def Hit (i : ℕ) (A : Ans → Bool) :=
  (𝔼 v, if A v then (1:ℝ) else 0) = ((Alt131.KH*Alt131.NS (layer i) : ℕ) : ℝ)/Tt

theorem joint_sound {i R : ℕ} (h : Tables i R) (hi : i < 7) (nt : i ≠ 3)
    {A : Ans → Bool} (ha : Hit i A) :
    MoU merkleNodeOf rsd A (z i) (tr i) ≤ (R:ℝ)/S := by
  obtain ⟨l,r,k,c,a,b,eq,hl,hr,tl,tt,root⟩ := h
  obtain ⟨hz,hn,hlow⟩ := z_band i
  have ii : index i = i := by unfold index;rw [if_neg (by omega)]
  rw [ii] at eq
  have hb := bal i hi
  rw [tr,eq] at hb ⊢
  simp only at hb ⊢
  obtain ⟨la,ld⟩ := table_sound hz hn tl hb.2.1
  obtain ⟨ra,rd⟩ := table_sound hz hn tt hb.2.2
  rw [rootOK,ii,if_neg nt] at root
  obtain ⟨J,rfl,rfl,rfl,hB,ok⟩ := root
  exact MoU_rt ok hz hlow hn (Acc:=A) (by rw [hB];exact ha) hb.1
    (by rw [cap_eq,cap_eq,hl,hr]) (by rw [cap_eq,hl]) la.1 ra.1 ld rd

#print axioms top_sound
#print axioms joint_sound
end
end Alias29.SearchCost
