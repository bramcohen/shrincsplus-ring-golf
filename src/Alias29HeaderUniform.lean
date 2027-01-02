import Alias29HeaderProduct
import Mathlib.Data.Finset.Powerset
import Alias29HeaderTickets
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 1200000
section
variable {q : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (s : Stream q) (d : Draw Ω)
attribute [local irreducible] alive hit
set_option maxHeartbeats 800000

def aligned (s' : Stream q) (v : Fin q → Ω) : Prop :=
  s'.z = s.z ∧ alive s' 5 = alive s 5 ∧ witnessKeys s' = witnessKeys s ∧
  (∀ i, v i ∈ d.ok) ∧
  ∃ t : Tracks s', ∃ e : Emissions s',
    (∀ i j, j ≤ 10 → (t.p i j).val = d.visit (v i) j) ∧
    ∀ i j, j ≤ 16 → e.u i j = d.emit (v i) j

def specified (c : ℕ) := univ.filter fun x => d.visit x 4 = key s 4 c

theorem envelopeNN (t : ℕ) (i : Ω) : 0 ≤ envelope s d t i := by
  have hx := ge q t
  have h0 := le_trans zero_le_one hx
  unfold envelope
  split
  · refine add_nonneg (pow_nonneg h0 _) (sum_nonneg ?_)
    intro k _
    unfold correction ip fp
    split_ifs <;> apply add_nonneg <;>
      first | exact le_rfl | exact mul_nonneg (pow_nonneg h0 _) (sub_nonneg.mpr (one_le_pow₀ hx))
  · exact le_rfl

variable {s d}
theorem eq_site {s' : Stream q} (h : s'.z = s.z) (j : ℕ) : key s' j = key s j := by
  funext i; simp [key,h]

theorem eq_point {s' : Stream q} (h : s'.z = s.z) (ha : alive s' 5 = alive s 5) (n u : ℕ) :
    points s' n u = points s n u := by
  ext x; rw [points, points,mem_filter,mem_filter]; simp only [site,pool,h,ha]

theorem copy_fee {s' : Stream q} (v : Fin q → Ω)
    (hz : s'.z = s.z) (ha : alive s' 5 = alive s 5)
    (t : Tracks s') (e : Emissions s')
    (ht : ∀ i j, j ≤ 10 → (t.p i j).val = d.visit (v i) j)
    (he : ∀ i j, j ≤ 16 → e.u i j = d.emit (v i) j)
    (i : Fin q) (h : v i ∈ d.ok) (a : ℕ) :
    base q a ^ fullFee (weight q) t e i ≤ envelope s d a (v i) := by
  have hh (F : Finset ℕ) (j : ℕ) (hj : j ≤ 10) :
      i ∈ pay t j F ↔ v i ∈ atSet s d j F := by
    simp [pay,atSet,ht _ _ hj,eq_site hz]
  refine (fee_control t e i (ge q a)).trans_eq ?_
  rw [envelope,if_pos h]
  congr 1
  · congr 1
    unfold lateFee lateScore
    simp only [hh _ 10 (by decide)]
    have hc : keys10 s' = keys10 s := by simp [keys10,pool,ha]
    rw [hc]
    congr 1
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [he _ _ (by omega),eq_point hz ha]
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    unfold correction I J
    have eq : pool s' k = pool s k := by simp [pool,ha]
    simp only [ha,eq,hh _ (5+k) (by omega)]

theorem pick {s' : Stream q} {v : Fin q → Ω} (hm : aligned s d s' v) (a : ℕ)
    (hq : 0 < q) (hq' : q ≤ 78)
    (hc : (alive s 5).card + 2*interiors s + ends s = 32) :
    ∃ f : (witnessKeys s) ↪ Fin q, (∀ c, v (f c) ∈ specified s d c.val) ∧
      base q a ^ target q (interiors s) (ends s) ≤ ∏ i ∈ univ \ used f, envelope s d a (v i) := by
  obtain ⟨hz,ha,hw,ok,t,e,ht,he⟩ := hm
  obtain ⟨f,hf,hk,_,h⟩ := free_threshold (dual ⟨q,by omega⟩) t e le_rfl hq
  have hs : ends s' = ends s := by rw [← ends_count,← ends_count s,hw]
  have hh : interiors s' = interiors s := by
    have u := active_count s'
    rw [hw,active_count,hs] at u
    omega
  rw [hw] at hf hk h
  let F : (witnessKeys s) ↪ Fin q :=
    ⟨fun x => f x.val, fun x y heq => Subtype.ext (hf x.property y.property heq)⟩
  refine ⟨F,?_,?_⟩
  · intro c
    simp only [specified,mem_filter,mem_univ,true_and]
    change d.visit (v (f c.val)) 4 = _
    rw [← ht _ _ (by decide),← hk _ c.property,eq_site hz]
  have hu : used F = (witnessKeys s).image f := by
    ext i
    simp [used,F];constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,y,z⟩
  rw [hu]
  rw [hs,hh,ha] at h
  have h0 : target q (interiors s) (ends s) ≤
      ∑ i ∈ univ \ (witnessKeys s).image f, fullFee (weight q) t e i := by
    dsimp only [target]
    rw [show 32-2*interiors s-ends s=(alive s 5).card by omega,
      scale, Nat.mul_comm (lateCap _ _), Nat.mul_assoc (ends s)]
    change weight q 0 * (alive s 5).card ≤
      (interiors s+ends s)*lateCap (weight q) (alive s 5).card + ends s*(2*weight q 6) +
        ∑ i ∈ univ \ (witnessKeys s).image f, fullFee (weight q) t e i at h
    omega
  refine (pow_le_pow_right₀ (ge q a) h0).trans ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => pow_nonneg (zero_le_one.trans (ge q a)) _) (fun i _ => copy_fee v hz ha t e ht he i (ok i) a)

end

section
section
variable {q u : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : Stream q} {d : Draw Ω}
attribute [local irreducible] alive hit expU price
set_option maxHeartbeats 900000

def perPattern (q u h e a : ℕ) : ℝ :=
  (q.descFactorial (h+e):ℝ) * (1/2048:ℝ)^(h+e) * ((price q u h e a:ℝ)/2^200)

theorem fixed (law : Law s d u) (hu : u ∣ R) (hu' : 0 < u)
    (hq : 0 < q) (hq' : q ≤ 78)
    (hc : (alive s 5).card + 2*interiors s + ends s = 32)
    (S : Finset (Fin q → Ω)) (a : ℕ)
    (hs : ∀ v ∈ S, ∃ s', aligned s d s' v) :
    (∑ v ∈ S, iid d.p v) ≤ perPattern q u (interiors s) (ends s) a := by
  let Z := fun c : witnessKeys s => specified s d c.val
  have hcard : Fintype.card (witnessKeys s) = interiors s + ends s := by
    rw [Fintype.card_coe,active_count]
  have hm : ∏ c, mass d.p (Z c) ≤ (1/2048:ℝ)^(interiors s+ends s) := by
    rw [← hcard,← card_univ,← prod_const]
    refine prod_le_prod (fun _ _ => sum_nonneg (fun i _ => law.pos i)) ?_
    intro c _
    have hx := mem_range.mp (mem_filter.mp c.property).1
    exact law.posKey 4 (by decide) (by decide) c.val (by omega)
  have main (H : Ω → ℝ) (hn : ∀ i, 0 ≤ H i) (y : ℝ) (hy : 0 < y)
      (h : ∀ v ∈ S, ∃ f : (witnessKeys s) ↪ Fin q,
        (∀ c, v (f c) ∈ Z c) ∧ y ≤ ∏ i ∈ univ \ used f, H (v i))
      (h0 : (∑ i, d.p i*H i)^(q-(interiors s + ends s))/y ≤
        (price q u (interiors s) (ends s) a:ℝ)/2^200) :
      (∑ v ∈ S, iid d.p v) ≤ perPattern q u (interiors s) (ends s) a := by
    have hz := assign_union d.p law.pos S Z H hn y hy.le h
    rw [hcard,← mul_assoc,← le_div_iff₀ hy,mul_div_assoc] at hz
    refine hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) h0 ?_ ?_)
    · exact div_nonneg (pow_nonneg (sum_nonneg (fun i _ =>
        mul_nonneg (law.pos i) (hn i))) _) hy.le
    · positivity
  have hp (v : Fin q → Ω) (hv : v ∈ S) := pick (Classical.choose_spec (hs v hv)) a hq hq' hc
  by_cases hn : S.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨f,_⟩ := hp v hv
    have he := Fintype.card_le_of_embedding f
    rw [Fintype.card_fin,hcard] at he
    by_cases hb : (alive s 5).card = 0
    · refine main (fun i => if i ∈ d.ok then 1 else 0)
        (fun _ => by split <;> norm_num) 1 (by norm_num) ?_ ?_
      · intro v hv
        obtain ⟨f,hh,_⟩ := hp v hv
        refine ⟨f,hh,?_⟩
        obtain ⟨_,_,_,_,ok,_⟩ := hs v hv
        simp [ok]
      · rw [ind,mul_one,div_one,price,if_neg (not_lt.mpr he), if_pos (by omega)]
        exact (pow_le_pow_left₀ (sum_nonneg (fun i _ => law.pos i)) law.safe _).trans
          (avoid_upper _ u hu')
    · have hpos := lt_of_lt_of_le zero_lt_one (ge q a)
      apply main (envelope s d a) (envelopeNN s d a) _ (pow_pos hpos _) hp
      refine le_trans ?_ (price_upper (q:=q) (u:=u) (h:=interiors s) (e:=ends s)
        (t:=a) (positive ⟨q,by omega⟩ ⟨6,by decide⟩) he (by omega))
      rw [show 32-2*interiors s-ends s = (alive s 5).card by omega]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (sum_nonneg (fun i _ => mul_nonneg (law.pos i)
        (envelopeNN s d a i))) (one_draw law a hq' hu hu' (by omega)) _
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    unfold perPattern
    positivity
end

variable {q u z : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : Stream q} {d : Draw Ω}
attribute [local irreducible] alive hit expU price
set_option maxHeartbeats 900000

def edge : Finset ℕ := {0,16}
def mid : Finset ℕ := range 17 \ edge
def edgeSet (s : Stream q) := witnessKeys s ∩ edge
def midSet (s : Stream q) := witnessKeys s \ edge

theorem edge_count (s : Stream q) : (edgeSet s).card = ends s := by
  rw [← ends_count,edgeSet]
  have he : witnessKeys s ∩ edge =
    (witnessKeys s).filter (fun c => c=0 ∨ c=16) := by ext; simp [edge]
  rw [he]
  have e (L : Finset ℕ) : L.card = ∑ _i ∈ L, (1:ℕ) := by simp
  rw [e,sum_filter]

theorem mid_count (s : Stream q) : (midSet s).card = interiors s := by
  have h : (midSet s).card + (edgeSet s).card = (witnessKeys s).card :=
    card_sdiff_add_card_inter _ _
  rw [active_count,edge_count] at h
  omega

theorem mid_mem (s : Stream q) : midSet s ⊆ mid := by
  intro x h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨(mem_filter.mp a).1,b⟩

theorem edge_mem (s : Stream q) : edgeSet s ⊆ edge :=
  fun _ h => (mem_inter.mp h).2

theorem pair_eq {s' : Stream q} (hm : midSet s' = midSet s) (he : edgeSet s' = edgeSet s) :
    witnessKeys s' = witnessKeys s := by
  have h (s : Stream q) : witnessKeys s = midSet s ∪ edgeSet s := by
    ext i
    simp only [midSet,edgeSet,mem_union,mem_sdiff,mem_inter]
    tauto
  rw [h s',hm,he,← h s]

theorem same_shape {s' : Stream q} (h1 : Rooted s' u) (h2 : Rooted s u) (hu : u ≤ 64)
    (hw : witnessKeys s' = witnessKeys s) : alive s' 5 = alive s 5 := by
  ext i
  rw [pattern s' h1 hu,pattern s h2 hu]
  apply and_congr_right
  intro hi
  have e : ((i+1)/2 ∈ witnessKeys s') ↔ ((i+1)/2 ∈ witnessKeys s) := by rw [hw]
  simp only [witnessKeys,mem_filter,mem_range,show (i+1)/2<17 by omega,true_and] at e
  simp [hot,e]

def realized (u z : ℕ) (d : Draw Ω) (s : Stream q) (v : Fin q → Ω) :=
  Rooted s u ∧ s.z=z ∧ Law s d u ∧ aligned s d s v

def piece (u z : ℕ) (d : Draw Ω) (S : Finset (Fin q → Ω)) (F G : Finset ℕ) : Finset (Fin q → Ω) := by
  classical
  exact S.filter (fun v => ∃ s, realized u z d s v ∧ midSet s = F ∧ edgeSet s = G)

theorem piece_bound (hq : 0 < q) (hq' : q ≤ 78) (hu : u ≤ 64) (hu1 : 0 < u)
    (hu2 : u ∣ R) (z : ℕ) (d : Draw Ω) (S : Finset (Fin q → Ω))
    (F G : Finset ℕ) (a : ℕ) :
    (∑ v ∈ piece u z d S F G, iid d.p v) ≤ perPattern q u F.card G.card a := by
  classical
  by_cases he : (piece u z d S F G).Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨s,⟨hr,hz,law,_⟩,rfl,rfl⟩ := (mem_filter.mp hv).2
    rw [edge_count,mid_count]
    apply fixed law hu2 hu1 hq hq' (count32 s hr hu)
    intro x hx
    obtain ⟨s',⟨hr',hz',_,_,_,_,ok,h⟩,hm,he⟩ := (mem_filter.mp hx).2
    have hw := pair_eq hm he
    exact ⟨s',hz'.trans hz.symm,same_shape hr' hr hu hw,hw,ok,h⟩
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    unfold perPattern
    positivity
end

section
variable {q u z : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : Stream q} {d : Draw Ω}
attribute [local irreducible] alive hit expU price tilt rates ticket
set_option maxHeartbeats 1000000

private theorem compress (F : Finset ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ F.powerset, f x.card) = ∑ j ∈ range (F.card+1), (F.card.choose j:ℝ)*f j := by
  rw [sum_powerset]
  apply sum_congr rfl
  intro j _
  rw [sum_powersetCard,nsmul_eq_mul]

private theorem sum2 (f : ℕ → ℕ → ℕ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, f i j) =
    ((List.range m).flatMap fun i => (List.range n).map (fun j => f i j)).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,List.range_succ,List.flatMap_append,List.sum_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    congr 1

def chargeRow (q : ℕ) (a : ℕ → ℕ → ℕ) (h e : ℕ) :=
    Nat.choose 15 h * Nat.choose 2 e * q.descFactorial (h+e) *
      price q 64 h e (a h e) * 2048^(17-h-e)

theorem rowBound (q : ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ F ∈ mid.powerset, ∑ G ∈ edge.powerset,
      perPattern q 64 F.card G.card (a F.card G.card)) ≤ (row q a:ℝ)/2^200 := by
  have hr : ∀ h, (∑ G ∈ edge.powerset, perPattern q 64 h G.card (a h G.card)) =
      ∑ e ∈ range 3, (Nat.choose 2 e:ℝ)*perPattern q 64 h e (a h e) := by
    intro h
    have he := compress edge (fun e => perPattern q 64 h e (a h e))
    rw [show edge.card=2 by decide] at he
    exact he
  simp_rw [hr]
  have hc := compress mid (fun h => ∑ e ∈ range 3, (Nat.choose 2 e:ℝ)*perPattern q 64 h e (a h e))
  rw [show mid.card=15 by decide] at hc
  rw [hc]
  have u := ceilReal (x:=∑ h ∈ range 16, ∑ e ∈ range 3, chargeRow q a h e)
    (y:=2048^17) (by decide)
  have he : row q a = divUp (∑ h ∈ range 16, ∑ e ∈ range 3, chargeRow q a h e) (2048^17) := by
    rw [sum2]; rfl
  rw [he]
  refine le_trans ?_ (div_le_div_of_nonneg_right u (by positivity))
  simp only [Nat.cast_sum,div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_le_sum
  intro h hh
  apply sum_le_sum
  intro e he
  have h1 := mem_range.mp hh
  have h2 := mem_range.mp he
  rw [perPattern,chargeRow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hx : (2048:ℝ)^17 = 2048^(17-h-e) * 2048^(h+e) := by
    rw [← pow_add,show 17-h-e+(h+e)=17 by omega]
  rw [hx,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem wide (hq : 0 < q) (hq' : q ≤ 78) (z : ℕ) (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized 64 z d s v)
    (a : ℕ → ℕ → ℕ) :
    (∑ v ∈ S, iid d.p v) ≤ (row q a:ℝ)/2^200 := by
  classical
  let P := piece 64 z d S
  have e : S = mid.powerset.biUnion (fun F => edge.powerset.biUnion (P F)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨s,h⟩ := hs v hv
      exact mem_biUnion.mpr ⟨midSet s,mem_powerset.mpr (mid_mem s),
        mem_biUnion.mpr ⟨edgeSet s,mem_powerset.mpr (edge_mem s),
          mem_filter.mpr ⟨hv,s,h,rfl,rfl⟩⟩⟩
    · intro h
      obtain ⟨_,_,h⟩ := mem_biUnion.mp h
      obtain ⟨_,_,h⟩ := mem_biUnion.mp h
      exact (mem_filter.mp h).1
  have hn : ∀ v : Fin q → Ω, 0 ≤ iid d.p v := fun _ => prod_nonneg (fun _ _ => hp _)
  rw [e]
  refine (covering _ _ _ hn).trans (le_trans ?_ (rowBound q a))
  apply sum_le_sum
  intro F _
  refine (covering _ _ _ hn).trans (sum_le_sum ?_)
  intro G _
  exact piece_bound hq hq' (by decide) (by decide) (by decide) z d S F G _

theorem narrow (hq : 0 < q) (hq' : q ≤ 78) (z : ℕ) (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (hu : u ≤ 32) (hu1 : 0 < u) (hu2 : u ∣ R)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized u z d s v) (a : ℕ) :
    (∑ v ∈ S, iid d.p v) ≤ (price q u 0 0 a:ℝ)/2^200 := by
  classical
  have e : S ⊆ piece u z d S ∅ ∅ := by
    intro v hv
    obtain ⟨s,h⟩ := hs v hv
    have em : witnessKeys s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact no_key s h.1 4 i (by have := mem_range.mp a; omega) (show 16*(2*u) ≤ 1024 by omega) b
    exact mem_filter.mpr ⟨hv,s,h,by simp [midSet,em],by simp [edgeSet,em]⟩
  have h := piece_bound hq hq' (by omega) hu1 hu2 z d S ∅ ∅ a
  simp only [perPattern,card_empty,add_zero,Nat.descFactorial_zero,Nat.cast_one,pow_zero,one_mul] at h
  exact (sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => prod_nonneg (fun _ _ => hp _))).trans h

theorem high_prob (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized u z d s v) (hu : 0 < u) :
    (∑ v ∈ S, iid d.p v) ≤ (avoid q u:ℝ)/2^200 := by
  by_cases h : S.Nonempty
  · let F := fun (_ : Fin q) (x : Ω) => if x ∈ d.ok then (1:ℝ) else 0
    have a := markov d.p hp S F (by intros;unfold F;split <;> norm_num) 1 (by
      intro v hv
      obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := hs v hv
      simp [F,ok])
    obtain ⟨v,hv⟩ := h
    obtain ⟨_,_,_,law,_⟩ := hs v hv
    unfold F at a
    simp only [mul_one,ind,prod_const,card_univ,Fintype.card_fin] at a
    refine a.trans ((pow_le_pow_left₀ ?_ law.safe _).trans (avoid_upper q u hu))
    exact sum_nonneg (fun i _ => hp i)
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity

theorem header (k : Fin 3) (z : ℕ) (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized (16*2^k.val) z d s v)
    (hq : q ≤ 98) : (∑ v ∈ S, iid d.p v) ≤ (ticket q k:ℝ)/2^200 := by
  by_cases hlo : q < 16
  · have hem : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨s,hr,_,_,_,_,_,_,t,_⟩ := hs v hv
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show k.val ≤ 2 by omega)
      exact impossible s t hr (by omega) (by omega)
    rw [hem,sum_empty]; positivity
  by_cases hhi : 78 < q
  · obtain ⟨j,hj⟩ : ∃ j : Fin 20, 79+j.val = q := ⟨⟨q-79,by omega⟩,by dsimp; omega⟩
    have h := high j k
    rw [hj] at h
    rw [h]
    exact high_prob d hp S hs (by positivity)
  have hv : ticket q k = (computed q).getD k 0 := by
    unfold ticket; rw [checks (by omega) (by omega)]
    rfl
  rw [hv]
  have l : 0 < q := by omega
  have u : q ≤ 78 := by omega
  rcases k with ⟨j,hk⟩
  interval_cases j
  · exact narrow l u z d hp (u:=16) (by decide) (by decide) (by decide) S hs (tilt q 0)
  · exact narrow l u z d hp (u:=32) (by decide) (by decide) (by decide) S hs (tilt q 1)
  · have lookup (x y z : ℕ) : [x,y,z].getD 2 0 = z := rfl
    unfold computed
    rw [lookup]
    exact wide l u z d hp S hs (fun h e => tilt q (2+3*h+e))
#print axioms header
end

def flip (x : ℕ) := x/2*2 + (1-x%2)
theorem inv (x : ℕ) : flip (flip x) = x := by unfold flip;omega
theorem below {x m : ℕ} (h : x < m*2) : flip x < m*2 := by unfold flip;omega

theorem occupancy {N m a : ℕ} (hN : 0 < N) (h : N = (2048*m)*a)
    (f : ℕ → ℕ) (hi : Function.Injective f)
    (hf : ∀ x < 2048*m, f x < 2048*m) (z : ℕ) :
    (∑ _i ∈ (univ : Finset (Fin N)).filter (fun i => (f (i.val/a))%2049 = z),
        (1:ℝ)/N) ≤ 1/2048 := by
  let S := (univ : Finset (Fin N)).filter fun i => (f (i.val/a))%2049 = z
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.mul_zero] at h;omega)
  have hc : S.card ≤ m*a := by
    refine le_trans (b:=(range m ×ˢ range a).card) ?_ (by rw [card_product,card_range,card_range])
    apply card_le_card_of_injOn (fun i => ((f (i.val/a))/2049, i.val%a))
    · intro i _
      have hx : i.val/a < 2048*m := (Nat.div_lt_iff_lt_mul ha).mpr (h ▸ i.isLt)
      have := hf _ hx
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (Nat.mod_lt _ ha)⟩
    · intro i h1 j h2 e
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      simp only [Prod.mk.injEq] at e
      have eq : i.val/a = j.val/a := hi (by omega)
      have a1 := Nat.mod_add_div i.val a
      have a2 := Nat.mod_add_div j.val a
      rw [eq] at a1
      exact Fin.ext (by omega)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (show S.card*2048 ≤ N by rw [Nat.mul_assoc] at h;omega)

def volume (u : ℕ) := u*2^17
def uniform {u : ℕ} (o : Fin u) : Draw (Fin (volume u)) where
  p _ := 1/(volume u:ℝ)
  ok := univ.filter fun i => i.val/2^17 ≠ o.val
  visit i j := (i.val / 2^(16-j))%2049
  emit i j := (flip (i.val / 2^(16-j)))%2049

theorem avoidMass {u : ℕ} (o : Fin u) : mass (uniform o).p (uniform o).ok ≤ (((u-1:ℕ):ℝ)/u) := by
  have hp : 0 < u := Nat.zero_lt_of_lt o.isLt
  have hh : 0 < volume u := by unfold volume; positivity
  let bad := univ \ (uniform o).ok
  have hb : 2^17 ≤ bad.card := by
    refine le_trans (b:=(range (2^17)).card) (by rw [card_range]) ?_
    have inj : ∀ i : Fin (2^17), o.val*2^17+i.val < volume u := by
      intro i; unfold volume; omega
    let g : Fin (2^17) → Fin (volume u) := fun i => ⟨_,inj i⟩
    have hu : Function.Injective g := by
      intro i j e
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
    have h : univ.image g ⊆ bad := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      simp [bad,uniform,g]
      omega
    rw [card_range,← Fintype.card_fin (2^17),← card_univ,← card_image_of_injective _ hu]
    exact card_le_card h
  have h' := card_sdiff_of_subset (subset_univ (uniform o).ok)
  rw [card_univ,Fintype.card_fin] at h'
  change bad.card = volume u - (uniform o).ok.card at h'
  have hv : volume u = u*2^17 := rfl
  have he : (uniform o).ok.card ≤ (u-1)*2^17 := by omega
  unfold mass
  change (∑ _i ∈ (uniform o).ok, (1:ℝ)/volume u) ≤ _
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by positivity : (0:ℝ) ≤ volume u)).trans_eq ?_
  unfold volume; rw [Nat.cast_mul,Nat.cast_mul]
  field_simp
theorem uniformLaw {u q : ℕ} (s : Stream q) (o : Fin u)
    (hu : u=16 ∨ u=32 ∨ u=64) (hr : Rooted s u) : Law s (uniform o) u := by
  have hn : 0 < volume u := by unfold volume; exact Nat.mul_pos (by omega) (by decide)
  have hv (j : ℕ) (hj : j ≤ 16) : volume u = 2^j*(2*u)*2^(16-j) := by
    unfold volume
    rw [show 17=j+(16-j)+1 by omega,Nat.pow_succ,Nat.pow_add]
    ring
  constructor
  · intro i; simp [uniform]
  · change (∑ _i : Fin (volume u), (1:ℝ)/volume u) = 1
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_div_assoc,mul_one,
      div_self (by positivity)]
  · exact avoidMass o
  · intro j hj hj' c hc
    have e : (2^j*(2*u) ≤ 1024) ∨ 2048 ∣ 2^j*(2*u) := by
      interval_cases j <;> rcases hu with rfl|rfl|rfl <;> decide
    rcases e with h|⟨m,hm⟩
    · have hb := Nat.mul_le_mul_left (2^j) hr.1
      rw [Nat.mul_succ] at hb
      have hm : 1024 ≤ key s j c := by unfold key; omega
      have hem : (univ : Finset (Fin (volume u))).filter
          (fun i => (uniform o).visit i j = key s j c) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have hl : i.val / 2^(16-j) < 2^j*(2*u) :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (lt_of_lt_of_eq i.isLt (hv j (by omega)))
        have k := (mem_filter.mp hi).2
        change (i.val/2^(16-j))%2049 = key s j c at k
        rw [Nat.mod_eq_of_lt (by omega : i.val / 2^(16-j)<2049)] at k; omega
      rw [mass,hem,sum_empty];norm_num
    · have hh := hv j (by omega)
      rw [hm] at hh
      exact occupancy hn hh id Function.injective_id (fun _ h => h) _
  · intro k hk z
    let j := 11+(k+1)
    have ha : 2048 ∣ 2^j*(2*u) := dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (show 11 ≤ j by unfold j; omega)) _
    obtain ⟨m,hm⟩ := ha
    have hh := hv j (by unfold j; omega)
    rw [hm] at hh
    exact occupancy hn hh flip (Function.LeftInverse.injective inv) (fun x hx => by
      have h0 : 2048*m=1024*m*2 := by omega
      rw [h0] at hx ⊢
      exact below hx) z
  · intro i k _
    exact Nat.mod_lt _ (by decide)

theorem sampled {q : ℕ} (k : Fin 3) (z : ℕ) (o : Fin (16*2^k.val))
    (S : Finset (Fin q → Fin (volume (16*2^k.val))))
    (hs : ∀ v ∈ S, ∃ s : Stream q,
      Rooted s (16*2^k.val) ∧ s.z=z ∧ aligned s (uniform o) s v) (hq : q ≤ 98) :
    (∑ v ∈ S, iid (uniform o).p v) ≤ (ticket q k:ℝ)/2^200 := by
  apply header k z (uniform o) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) S _ hq
  intro v hv
  obtain ⟨s,hr,hz,he⟩ := hs v hv
  have hu : 16*2^k.val=16 ∨ 16*2^k.val=32 ∨ 16*2^k.val=64 := by
    rcases k with ⟨j,hj⟩; interval_cases j <;> norm_num
  exact ⟨s,hr,hz,uniformLaw s o hu hr,he⟩
#print axioms sampled
end
end Alias29.Header.Price
