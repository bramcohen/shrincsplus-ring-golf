import Uniform2752TopLocal
set_option autoImplicit false
namespace Uniform2752.TopTape
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def model := scan merkleNodeOf label
def Paid (s : Shp) (x : ℕ) :=
  pr (fun o : Orc Node Ans s => ¬Fulln model s o) ≤ (x:ℝ)/2^142

theorem leaf (r : ℕ) : Paid (.tip r) 0 := by simp [Paid,Fulln,pr]

theorem combine {b n x y z : ℕ} {l r : Shp} (hl : Paid l x) (hr : Paid r y)
    (hc : l.cap = r.cap) (cost : Local b l.cap n ((z:ℝ)/2^142)) :
    Paid (.join b n l r) (x+y+z) := by
  unfold Paid
  rw [pr_congr (Q := fun o : Orc Node Ans (join b n l r) =>
    ¬ ((Fulln model l o.1.1 ∧ Fulln model r o.2.1) ∧ n ≤ #(cnd model b n l r o)))
    fun o => by simp only [Fulln]; tauto]
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div]
  refine pr_join b n l r _ _ _ _ _ _ hl hr (by positivity) fun s h1 h2 => ?_
  have c1 := Fulln.card model h1
  have c2 := Fulln.card model h2
  refine le_trans (pr_mono fun h hh => ?_) (cost
    ((model.U l s.1).disjSum (model.U r s.2)) ((model.I l s.1).map .inl)
    ((model.I r s.2).map .inr) ?_ ?_ ?_ ?_ ?_ ?_)
  · have := cnd_ge model b n l r (spl Node Ans b n l r (s, h))
    have e2 : Sum.elim (spl Node Ans b n l r (s,h)).1.2 (spl Node Ans b n l r (s,h)).2.2 = h :=
      Sum.elim_comp_inl_inr h
    rw [e2] at this
    exact this.trans_lt (not_le.1 hh)
  · rw [disjoint_left]; simp
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.1 hx
    exact inl_mem_disjSum.2 (model.sub _ _ hi)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.1 hx
    exact inr_mem_disjSum.2 (model.sub _ _ hi)
  · rw [card_map]; exact c1
  · rw [card_map,hc]; exact c2
  · rw [card_disjSum]
    have a := model.cardU l s.1
    have d := model.cardU r s.2
    omega
#print axioms leaf
#print axioms combine
end
end Uniform2752.TopTape
