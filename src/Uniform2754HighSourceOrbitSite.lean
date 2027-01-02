import Uniform2754HighSourceOrbitStable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
section
variable (k : Fin 3) (i : ℕ) (y : Ticket) (key : Key i) (v : Slot) (hot : Bool)

def target :=
  18≤v.t ∨ ∃ w : Path,(∀ j,j≤8 → w.site j=(Event.path k y).site j) ∧ ∃ c, Pair v.u (step (w.site v.t) c)

def span (hot : Bool) := if hot then 10 else 9
def rate (hot : Bool) := if hot then 2 else 4
def escaped (hot : Bool) (a w : Site) := if hot then apart a w 1 else leave a w
def lane (x : Ticket) :=
  x ∈ live k i y key ∧ (internal k y x ↔ hot=true)
def fresh (x : Ticket) :=
  lane k i y key hot x ∧ ∃ j,1 ≤ j ∧ j≤8 ∧ j+span hot≤v.t ∧
    escaped hot ((Event.path k x).site j) ((Event.path k y).site j)

theorem hitFresh (early : i<8) (lo : 8≤v.t) (good : target k y v) (x : Ticket)
    (h : lane k i y key hot x) (s : v.hit k x) : fresh k i y key v hot x := by
  unfold Slot.hit at s
  refine ⟨h,?_⟩
  obtain ⟨p,b⟩ := h
  simp only [live,mem_filter,mem_univ,true_and] at p
  obtain ⟨_,stop,busy⟩ := p
  cases hot
  · obtain ⟨j,l,u,q⟩ := eligible k i y x early stop busy
    refine ⟨j,l,u,?_,q⟩
    change j+9≤v.t
    rcases good with z|⟨w,same,c,f⟩
    · omega
    rw [←s] at f
    rw [←same j u] at q
    by_contra! n
    exact noPair (departed q (u.trans lo) n) le_rfl c f
  obtain ⟨j,l,u,q⟩ := sharedNarrow k y x (b.mpr rfl) stop
  refine ⟨j,l,u,?_,q⟩
  change j+10≤v.t
  rcases good with z|⟨w,same,c,f⟩
  · omega
  rw [←s] at f
  rw [←same j u] at q
  by_contra! n
  exact noPair (stillNarrow q (u.trans lo) n) le_rfl c f

theorem retained (early : i<8) (x : Ticket) (b : Bits (span hot))
    (h : fresh k i y key v hot x) :
    fresh k i y key v hot (Wide.replace x (v.t-span hot) b) := by
  obtain ⟨⟨p,r⟩,j,l,u,d,q⟩ := h
  have le : j≤v.t-span hot := by omega
  have z : leave ((Event.path k x).site j) ((Event.path k y).site j) := by
    cases hot
    · exact q
    exact apart2 q
  obtain ⟨eq,e,g,w⟩ := preserve k i y x b early l u le z
  refine ⟨⟨?_,w.trans r⟩,j,l,u,d,?_⟩
  · simp only [live,mem_filter,mem_univ,true_and] at p ⊢
    exact ⟨eq.trans p.1,e,fun m => p.2.2 (g.mp m)⟩
  rw [Wide.start _ _ _ _ le (by omega)]
  exact q

theorem laneCount (early : i<8) (lo : 8≤v.t) (hi : v.t≤44) (good : target k y v) :
    (univ.filter fun x => lane k i y key hot x ∧ v.hit k x).card*2048 ≤
      (univ.filter (lane k i y key hot)).card*rate hot := by
  let H := fresh k i y key v hot
  let S := univ.filter fun x => lane k i y key hot x ∧ v.hit k x
  by_cases d : span hot≤v.t
  · have u := Wide.pointCount k (a:=v.t-span hot) (n:=span hot) (by omega)
      (by cases hot <;> decide) v.u H (retained k i y key v hot early)
    rw [Nat.sub_add_cancel d] at u
    have incl : S ⊆ univ.filter (fun x => H x ∧ (Event.path k x).site v.t=v.u) := by
      intro x m
      simp only [S,mem_filter,mem_univ,true_and] at m ⊢
      exact ⟨hitFresh k i y key v hot early lo good x m.1 m.2,m.2⟩
    have out : univ.filter H ⊆ univ.filter (lane k i y key hot) := by
      intro x m
      simp only [H,mem_filter,mem_univ,true_and,fresh] at m ⊢
      exact m.1
    have z := (Nat.mul_le_mul_right _ (card_le_card incl)).trans (u.trans (card_le_card out))
    rw [show 2048=2^span hot*rate hot by cases hot <;> decide,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ z
  have z : S=∅ := eq_empty_iff_forall_notMem.mpr fun x m => by
    simp only [S,mem_filter,mem_univ,true_and] at m
    have r := hitFresh k i y key v hot early lo good x m.1 m.2
    unfold fresh at r
    obtain ⟨_,j,_,_,q,_⟩ := r
    omega
  change S.card*2048 ≤ _
  simp [z]
#print axioms laneCount
end

variable (k : Fin 3) (i : ℕ) (y : Ticket) (key : Key i) (v : Slot)

private theorem tally {X : Type} [Fintype X] (A B : X → Prop) :
    (∑ a ∈ univ.filter A,Masks.ind (B a)) =
    ((univ.filter fun x => A x ∧ B x).card:ℚ) := by
  simp [Masks.ind,filter_filter]

theorem positive (early : i<8) (lo : 8≤v.t) (hi : v.t≤44) (good : target k y v) :
    (∑ a ∈ live k i y key,Masks.ind (v.hit k a)) ≤
      ∑ a ∈ live k i y key,(units k y a:ℚ)/2048 := by
  let f := fun x => decide (internal k y x)
  have d : ∀ x ∈ live k i y key,f x∈univ := fun x _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to d,←sum_fiberwise_of_maps_to d]
  apply sum_le_sum
  intro hot _
  have eq : (live k i y key).filter (fun x => f x=hot)=univ.filter (lane k i y key hot) := by
    ext x
    cases hot <;> simp [lane,f]
  rw [eq]
  have z (x : Ticket) (m : x∈univ.filter (lane k i y key hot)) :
      (units k y x:ℚ)/2048=(rate hot:ℚ)/2048 := by
    simp only [mem_filter,mem_univ,true_and,lane] at m
    have q := m.2
    simp only [units,rate,q]
  have r := laneCount k i y key v hot early lo hi good
  rw [sum_congr rfl z,sum_const,nsmul_eq_mul,←mul_div_assoc,le_div_iff₀ (by norm_num)]
  have h : (∑ a ∈ univ.filter (lane k i y key hot),Masks.ind (v.hit k a)) =
      ((univ.filter fun x => lane k i y key hot x ∧ v.hit k x).card:ℚ) := by
    exact tally (lane k i y key hot) (v.hit k)
  rw [h]
  exact_mod_cast r

theorem targetSupport (early : i<8) (lo : 8≤v.t) (hi : v.t≤44) (good : target k y v) :
    Support k i y (units k y) key v := by
  have q := silentSite k i y v.t lo hi v.u key
  have h := positive k i y key v early lo hi good
  unfold live Slot.hit at h
  rw [sum_filter,sum_filter] at h
  have b := add_le_add q h
  rw [←sum_add_distrib,←sum_add_distrib] at b
  unfold Support
  refine le_trans (le_of_eq ?_) (le_trans b (le_of_eq ?_))
  · apply sum_congr rfl
    intro x _
    by_cases w : quiet k i y x
    · have g : ¬survivor k y x := w.2.1
      simp [w,g]
    by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [w,Masks.ind,z,e]
  apply sum_congr rfl
  intro x _
  by_cases w : quiet k i y x
  · have g : ¬survivor k y x := w.2.1
    simp [charge,no,Masks.ind,w,g]
  by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [charge,silentFee,no,Masks.ind,w,z,e]
#print axioms targetSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
