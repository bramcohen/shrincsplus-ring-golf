import Uniform2754RimArithmeticGuard
import Mathlib.Data.List.Nodup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
section
theorem rank_ok {g : GuardRank} (hg : g ∈ guardRanks) :
    g.i ≤ 11 ∧ g.j ≤ 13 ∧ g.i+g.j ≤ 22 :=
  of_decide_eq_true (List.all_eq_true.mp rankSanity.2.1 g hg)

theorem center_hits {g q : GuardRank} (hg : g ∈ guardRanks) (hq : q ∈ guardRanks)
    {A B u v : ℕ} (ha : A ∈ turns) (hb : B ∈ turns) (hu : u ∈ turns) (hv : v ∈ turns) :
    hits g q A B v (u,1-u) = [true,true,true,true] ↔
      u = A ∧ q = g ∧ (v = B ∨ (g.j = 13 ∧ g.k = 0)) := by
  have h1 := rank_ok hg
  have h2 := rank_ok hq
  have hinj : q = g ↔ q.i = g.i ∧ q.j = g.j := by
    refine ⟨by rintro rfl; simp, fun ⟨hi,hj⟩ => ?_⟩
    exact List.inj_on_of_nodup_map rankSanity.2.2 hq hg (Prod.ext hi hj)
  rw [hinj]
  simp [turns] at ha hb hu hv
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    simp [hits,GuardRank.k] <;> omega

theorem other_misses (g q : GuardRank) {A B u v : ℕ} (ha : A ∈ turns) (hb : B ∈ turns)
    (hu : u ∈ turns) (hv : v ∈ turns) (cut : Cut) {p : Cut} (hp : p ∈ positions cut u) :
    hits g q A B v p ≠ [true,true,true,true] := by
  have hm : p ∈ [(1025,1026-2*u),((2048+u)%2049,(2049-u)%2049),
      ((2050+u)%2049,(2051-u)%2049),(1024,1025-2*u),(1026,1027-2*u)] := by
    unfold positions at hp
    simp only [List.mem_append] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases hp with (((h|h)|h)|h)|h <;>
      (simp at h; tauto)
  simp [turns] at ha hb hu hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl <;>
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [hits]

end

def sift (f : ℕ → ℤ) : ℤ :=
  ((List.range 16).map fun mask =>
    (-1 : ℤ)^(((List.range 4).filter mask.testBit).length) * f mask).sum

private theorem sum_add {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem sum_mul {α : Type} (l : List α) (w : ℤ) (f : α → ℤ) :
    (l.map fun i => w * f i).sum = w * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem sum_zero {α : Type} (l : List α) (f : α → ℤ)
    (hf : ∀ i ∈ l, f i = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,hf a (by simp),ih (fun i hi => hf i (by simp [hi])),zero_add]

private theorem sift_add (f g : ℕ → ℤ) :
    sift (fun i => f i + g i) = sift f + sift g := by
  simp only [sift,mul_add,sum_add]

private theorem sift_mul (w : ℤ) (f : ℕ → ℤ) :
    sift (fun i => w * f i) = w * sift f := by
  unfold sift
  simp only [mul_left_comm _ w,sum_mul]

private theorem sift_sum {α : Type} (l : List α) (f : ℕ → α → ℤ) :
    sift (fun i => (l.map (f i)).sum) = (l.map fun a => sift (fun i => f i a)).sum := by
  induction l with
  | nil => simp [sift]
  | cons a l ih => simp only [List.map_cons,List.sum_cons,sift_add,ih]

def passed (L : List Bool) (mask : ℕ) :=
  L.zipIdx.all fun z => !(z.1 && mask.testBit z.2)

private theorem sift_one (r s t u : Bool) :
    sift (fun i => if passed [r,s,t,u] i then 1 else 0) =
      if [r,s,t,u] = [true,true,true,true] then 1 else 0 := by
  cases r <;> cases s <;> cases t <;> cases u <;> decide +kernel

private theorem sift_positions (g q : GuardRank) (A B v : ℕ) (l : List Cut) :
    sift (fun i => (((l.filter fun p => passed (hits g q A B v p) i).length : ℕ) : ℤ)) =
      (l.map fun p => if hits g q A B v p = [true,true,true,true] then (1:ℤ) else 0).sum := by
  induction l with
  | nil => simp [sift]
  | cons p l ih =>
    have step (i : ℕ) :
        (((p::l).filter fun z => passed (hits g q A B v z) i).length : ℤ) =
        (if passed (hits g q A B v p) i then 1 else 0) +
        ((l.filter fun z => passed (hits g q A B v z) i).length : ℤ) := by
      by_cases h : passed (hits g q A B v p) i <;> simp [h,add_comm]
    simp only [step,sift_add,ih,List.map_cons,List.sum_cons]
    exact congrArg (· + _) (sift_one _ _ _ _)

def hitMass (g : GuardRank) (A B : ℕ) (ps : ℕ → List Cut) : ℤ :=
  (guardRanks.map fun q => (q.w : ℤ) * (turns.map fun u =>
    (turns.map fun v => ((ps u).map fun p =>
      if hits g q A B v p = [true,true,true,true] then (1:ℤ) else 0).sum).sum).sum).sum

private theorem cast_sum {α : Type} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℤ) = (l.map fun i => (f i : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]

theorem sift_avoid (g : GuardRank) (A B : ℕ) (ps : ℕ → List Cut) :
    sift (fun i => avoid g A B ps i) = hitMass g A B ps := by
  unfold avoid hitMass
  simp only [cast_sum,Nat.cast_mul,sift_sum,sift_mul]
  have e := sift_positions g
  unfold passed at e
  simp only [e]

theorem hitMass_other (g : GuardRank) {A B : ℕ} (ha : A ∈ turns) (hb : B ∈ turns)
    (cut : Cut) : hitMass g A B (positions cut) = 0 := by
  unfold hitMass
  apply sum_zero
  intro q _
  refine mul_eq_zero_of_right _ ?_
  apply sum_zero
  intro u hu
  apply sum_zero
  intro v hv
  apply sum_zero
  intro p hp
  exact if_neg (other_misses g q ha hb hu hv cut hp)

private theorem single_term (l : List GuardRank) (hn : (l.map fun g => (g.i,g.j)).Nodup)
    (g : GuardRank) (hg : g ∈ l) (f : GuardRank → ℤ)
    (hz : ∀ q ∈ l, q ≠ g → f q = 0) : (l.map f).sum = f g := by
  induction l with
  | nil => simp at hg
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons]
    simp only [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp hg with rfl | h
    · rw [sum_zero l f (fun q hq => hz q (by simp [hq]) (by
        intro e
        subst q
        exact hn.1 (List.mem_map_of_mem hq))), add_zero]
    · rw [hz x (by simp) (by
        intro e
        subst x
        exact hn.1 (List.mem_map_of_mem h)),zero_add]
      exact ih hn.2 h (fun q hq => hz q (by simp [hq]))

theorem hitMass_center {g : GuardRank} (hg : g ∈ guardRanks) {A B : ℕ}
    (ha : A ∈ turns) (hb : B ∈ turns) :
    hitMass g A B (fun u => [(u,1-u)]) = (g.w : ℤ) *
      (if g.j = 13 ∧ g.k = 0 then 2 else 1) := by
  unfold hitMass
  rw [single_term guardRanks rankSanity.2.2 g hg]
  · have z {u v : ℕ} (hu : u ∈ turns) (hv : v ∈ turns) := center_hits hg hg ha hb hu hv
    have h0 : 0 ∈ turns := by decide
    have h1 : 1 ∈ turns := by decide
    simp only [turns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      z h0 h0,z h0 h1,z h1 h0,z h1 h1]
    simp [turns] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      by_cases e : g.j = 13 ∧ g.k = 0 <;> simp [e]
  · intro q hq hne
    refine mul_eq_zero_of_right _ ?_
    apply sum_zero
    intro u hu
    apply sum_zero
    intro v hv
    simp [center_hits hg hq ha hb hu hv,hne]

theorem sieve_empty (cut : Cut) : sieve cut 0 0 = 0 := by
  have z : sift (fun _ => 1) = 0 := by decide +kernel
  simp only [sift,mul_one] at z
  simp [sieve,z]

theorem sieve_other (cut : Cut) : sieve cut 0 1 = 0 := by
  unfold sieve
  apply sum_zero
  intro g _
  refine mul_eq_zero_of_right _ ?_
  apply sum_zero
  intro A ha
  apply sum_zero
  intro B hb
  simp only [pow_zero,pow_one,mul_one]
  exact (sift_avoid g A B (positions cut)).trans (hitMass_other g ha hb cut)

theorem sieve_center (cut : Cut) : sieve cut 1 0 = singleCenter := by
  unfold sieve singleCenter
  rw [cast_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  have e {A B : ℕ} (ha : A ∈ turns) (hb : B ∈ turns) :=
    (sift_avoid g A B (fun u => [(u,1-u)])).trans (hitMass_center hg ha hb)
  have h0 : 0 ∈ turns := by decide
  have h1 : 1 ∈ turns := by decide
  unfold sift at e
  simp only [turns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    pow_one,pow_zero,mul_one,e h0 h0,e h0 h1,e h1 h0,e h1 h1,Nat.cast_mul,Nat.cast_ofNat]
  split <;> simp <;> ring

theorem guards_eq_sieve (cut : Cut) (c h : ℕ) :
    guards cut c h = sieve cut c h * 1020^(78-c-h) := by
  match c,h with
  | 0,0 => rw [sieve_empty]; rfl
  | 0,1 => rw [sieve_other]; rfl
  | 1,0 => rw [sieve_center]; rfl
  | 0,_+2 | 1,_+1 | _+2,_ => rfl

#print axioms guards_eq_sieve
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
