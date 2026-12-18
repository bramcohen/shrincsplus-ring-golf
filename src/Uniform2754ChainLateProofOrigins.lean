import Uniform2754ChainLateProofTally
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
theorem origins {H : Region n} (m : H ∈ regions k hn hj x) :
    ∃ a : Schedule n j, ∀ y, H y → ∀ i, stopped k x a i (y i) (ends k hn hj x H i) := by
  obtain ⟨b,_,h,a,f,s,ok,stop,eq⟩ := builtFrom k hn hj x m
  refine ⟨a,fun y hy i => ?_⟩
  have q : history (representative k hn hj x H).H y := by
    rw [(represents k hn hj x m).1]
    exact hy
  unfold ends
  rw [eq] at q ⊢
  exact replayStop (s i) (stop i) (q i)

def originsFor (H : Region n) : Fin n → ℕ :=
  if m : H ∈ regions k hn hj x then anchor (origins k hn hj x m).choose else fun _ => 0

theorem sameAnchor {H G : Region n} {y : Bucket n}
    (h : H ∈ regions k hn hj x) (g : G ∈ regions k hn hj x)
    (a : H y) (b : G y) (eq : originsFor k hn hj x H = originsFor k hn hj x G) : H = G := by
  apply sameEnds k hn hj x h g a b
  unfold originsFor at eq
  rw [dif_pos h,dif_pos g] at eq
  funext i
  have h₁ := (origins k hn hj x h).choose_spec y a i
  have h₂ := (origins k hn hj x g).choose_spec y b i
  unfold stopped at h₁ h₂
  have he := congrFun eq i
  obtain ⟨l,r,u,z⟩ := h₁
  obtain ⟨l',r',u',z'⟩ := h₂
  rcases lt_trichotomy (ends k hn hj x H i) (ends k hn hj x G i) with lt | e | gt
  · exact (z (lt.trans_le r') (u' _ (he.ge.trans l) lt)).elim
  · exact e
  · exact (z' (gt.trans_le r) (u _ (he.le.trans l') gt)).elim

#print axioms sameAnchor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def positiveAt (k : Fin 3) (x : Ticket) (y : Bucket n) (t : ℕ) : ChoiceAt n → Prop
  | .inl (i,u) => directObservation (Event.path k x) (Event.path k (y i)) t u ∧
      (u = false → Event.digits x t ≤ Event.digits (y i) t)
  | .inr p => ∀ z, (Event.path k (y (p z))).site (t+1) ≠ Sibling (Event.path k x) t ∧
      Pair ((Event.path k (y (p z))).site (t+1)) (Alias29.step (Sibling (Event.path k x) t) z)

theorem replayPositive {a : Schedule n j} {b y : Bucket n} {owner : Fin n}
    (hj : j < 44) (s : ∀ i, Exit k x b a owner i)
    (ok : ∀ t, selected k x b t.val (a t))
    (e : history (recorded hj s).H y) (t : Fin j) :
    positiveAt k x y t.val (a t) := by
  have data (i : Fin n) (r : ℕ) (g : Logged a i r) := (s i).hasLog g (y:=y i) (e i)
  have obs := ok t
  cases h : a t with
  | inl q =>
    obtain ⟨i,u⟩ := q
    rw [h,selected] at obs
    have fr := data i _ (.single t u h)
    rw [positiveAt,directObservation,fr.1 _ le_rfl,fr.1 t.val (by omega),fr.2.1 t.val (by omega),fr.2.2]
    exact obs
  | inr p =>
    rw [h,selected] at obs
    intro z
    have fr := data (p z) _ (.double t p z h rfl)
    rw [fr.1 (t.val+1) (by omega)]
    exact ⟨fun eq => obs.1 (.inl ⟨p z,eq⟩),obs.2 z⟩

def provides (k : Fin 3) (x y : Ticket) (t : ℕ) :=
  (Event.path k y).site (t+1) = Sibling (Event.path k x) t ∨
    (Alias29.step ((Event.path k y).site t) (!((Event.path k y).dir t)) =
      Sibling (Event.path k x) t ∧ Event.digits x t ≤ Event.digits y t)

theorem providesDirect {b : Bucket n} {i : Fin n} {t : ℕ} (h : provides k x (b i) t) :
    Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t := by
  rcases h with e|e
  · exact .inl ⟨i,e⟩
  · exact .inr ⟨i,e⟩

theorem observedMiss {a : Schedule n j} {b y : Bucket n} {owner : Fin n}
    (hj : j < 44) (s : ∀ i, Exit k x b a owner i) (e : history (recorded hj s).H y)
    (t : ℕ) (miss : ¬Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t)
    (i : Fin n) (live : t < (s i).stopAt) : ¬provides k x (y i) t := by
  have fr : frozen k (s i).stopAt (b i) (y i) := by
    have hit : (s i).H (y i) := e i
    cases h : s i with
    | unused off clear =>
      rw [h] at live
      exact (Nat.not_lt_zero _ live).elim
    | follow same => rw [h] at hit; exact hit
    | gone r d g u => rw [h] at hit; exact hit
  intro q
  apply miss
  apply providesDirect (i:=i)
  unfold provides at q ⊢
  rw [fr.1 (t+1) live,fr.1 t live.le,fr.2.1 t live,fr.2.2] at q
  exact q

def maskedOut (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ) :=
  ∀ i, t < r i → ¬provides k x (y i) t

def respects (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (a : Schedule n j) :=
  maskedOut k x y r j ∧
  ∀ t : Fin j, (maskedOut k x y r t.val ↔ ∃ p, a t = .inr p)

theorem actualMask {a : Schedule n j} {b y : Bucket n} {owner : Fin n}
    (h : prior k j x b) (s : ∀ i, Exit k x b a owner i)
    (ok : ∀ t, selected k x b t.val (a t))
    (e : history (recorded h.1 s).H y) :
    respects k x y (fun i => (s i).stopAt) a := by
  refine ⟨observedMiss h.1 s e j h.2.1,fun t => ?_⟩
  have obs := ok t
  cases eq : a t with
  | inr p =>
    rw [eq,selected] at obs
    exact ⟨fun _ => ⟨p,rfl⟩,fun _ => observedMiss h.1 s e _ obs.1⟩
  | inl q =>
    obtain ⟨i,u⟩ := q
    have recd := replayPositive h.1 s ok e t
    rw [eq,positiveAt] at recd
    have logged := Logged.single t u eq
    have le : t.val+1 ≤ (s i).stopAt := by
      cases s i with
      | unused off clear => exact (clear _ logged).elim
      | follow same => exact logged.valid.2
      | gone r d g last => exact last _ logged
    constructor
    · intro no
      apply False.elim
      apply no i le
      cases u
      · exact .inr ⟨recd.1,recd.2 rfl⟩
      · exact .inl recd.1
    · rintro ⟨p,hp⟩; cases hp

#print axioms actualMask
variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)

def supports (y : Bucket n) (a : Schedule n j) :=
  ∀ t, positiveAt k x y t.val (a t)

theorem recover {H : Region n} (m : H ∈ regions k hn hj x) :
    ∃ a : Schedule n j, ∀ y, H y → supports k x y a ∧ respects k x y (ends k hn hj x H) a ∧
      ∀ i, stopped k x a i (y i) (ends k hn hj x H i) := by
  obtain ⟨b,_,h,a,f,s,ok,stop,eq⟩ := builtFrom k hn hj x m
  refine ⟨a,fun y hy => ?_⟩
  have q : history (representative k hn hj x H).H y := by
    rw [(represents k hn hj x m).1]
    exact hy
  unfold ends
  rw [eq] at q ⊢
  exact ⟨replayPositive h.1 s ok q,actualMask h s ok q,fun i => replayStop (s i) (stop i) (q i)⟩

def planFor (H : Region n) : Schedule n j :=
  if m : H ∈ regions k hn hj x then (recover k hn hj x m).choose else
    fun _ => .inl (⟨0,hn⟩,true)

theorem assignedPlan {H : Region n} {y : Bucket n} (m : H ∈ regions k hn hj x) (h : H y) :
    supports k x y (planFor k hn hj x H) ∧ respects k x y (ends k hn hj x H) (planFor k hn hj x H) ∧
      ∀ i, stopped k x (planFor k hn hj x H) i (y i) (ends k hn hj x H i) := by
  rw [planFor,dif_pos m]
  exact (recover k hn hj x m).choose_spec y h

theorem uniquePlan {H G : Region n} {y : Bucket n}
    (h : H ∈ regions k hn hj x) (g : G ∈ regions k hn hj x)
    (a : H y) (b : G y) (eq : planFor k hn hj x H = planFor k hn hj x G) : H = G := by
  apply sameEnds k hn hj x h g a b
  funext i
  have h₁ := (assignedPlan k hn hj x h a).2.2 i
  have h₂ := (assignedPlan k hn hj x g b).2.2 i
  rw [eq] at h₁
  exact stopUnique h₁ h₂
#print axioms uniquePlan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def face (k : Fin 3) (x y : Ticket) (j t : ℕ) (d : ℤ) :=
  (releaseFrame (Event.path k x) j t).atSite 0 ((Event.path k y).site t) d

theorem faceEq {y : Ticket} {t : ℕ} {d e : ℤ} (lo : -4 ≤ d) (hi : d ≤ 4)
    (l : -4 ≤ e) (u : e ≤ 4) (m : face k x y j t d) : face k x y j t e ↔ e=d := by
  constructor
  · intro a
    have h : e % 2049 = d % 2049 := Eq.trans a.symm m
    omega
  · rintro rfl
    exact m

def rawFactor (k : Fin 3) (x y : Ticket) (j t : ℕ) : ℚ :=
  if t=0 ∨ together k x y t then 1
  else if face k x y j t 1 ∨ face k x y j t (-1) then 1
  else if face k x y j t 2 ∨ face k x y j t (-2) then 2 else 4

theorem factorAt {d : ℤ} {y : Ticket} {t : ℕ} (ht : 1≤t)
    (diff : ¬together k x y t) (lo : -4 ≤ d) (hi : d ≤ 4)
    (m : face k x y j t d) : rawFactor k x y j t = priorFee d := by
  unfold rawFactor
  have no : ¬ (t=0 ∨ together k x y t) := not_or.mpr ⟨by omega,diff⟩
  rw [if_neg no,
    faceEq lo hi (by decide : (-4:ℤ) ≤ 1) (by decide) m,
    faceEq lo hi (by decide : (-4:ℤ) ≤ -1) (by decide) m,
    faceEq lo hi (by decide : (-4:ℤ) ≤ 2) (by decide) m,
    faceEq lo hi (by decide : (-4:ℤ) ≤ -2) (by decide) m]
  interval_cases d <;> norm_num [priorFee]

theorem actualFactor {v : Population k n j x} {b y : Bucket n} (g : generated v b)
    (hit : history v.H y) (i : Fin n) : feeAt v i = rawFactor k x (y i) j (v.r i) := by
  obtain ⟨h,a,f,s,_,_,rfl⟩ := g
  have z : (s i).H (y i) := hit i
  change (if i ∈ univ.filter (fun a => (s a).status = 2) then
    (priorFee (s i).offset:ℚ) else 1) = rawFactor k x (y i) j (s i).stopAt
  simp only [mem_filter,mem_univ,true_and]
  cases e : s i with
  | unused off clear => simp [Exit.status,Exit.stopAt,rawFactor]
  | follow same =>
    rw [e] at z
    have fr : frozen k (j+1) (b i) (y i) := z
    have q : together k x (y i) (j+1) := (fr.1 _ le_rfl).trans same
    simp [Exit.status,Exit.stopAt,rawFactor,q]
  | gone r d ok latest =>
    rw [e] at z
    have fr : frozen k r (b i) (y i) := z
    obtain ⟨l,u,lo,hi,diff,site,_⟩ := ok
    have ne : ¬together k x (y i) r := fun q => diff ((fr.1 r le_rfl).symm.trans q)
    have atR : face k x (y i) j r d := by
      unfold face
      rw [fr.1 r le_rfl]
      exact site
    simp only [Exit.status,mem_univ,and_self,if_true,Exit.offset,Exit.stopAt]
    exact (factorAt l ne lo hi atR).symm

theorem feeLower (hn : 0 < n) (v : Population k n j x) (s : Finset (Fin n))
    (extra : ∀ i ∈ s, 1 < feeAt v i)
    (distinct : Set.InjOn (blockId v) (↑s)) :
    (∏ i ∈ s, feeAt v i) ≤ ∏ i ∈ (exactSnapshot v).keep, feeAt v i := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have mem (i) (hi : i ∈ s) : i ∈ extras v := by
    have z := extra i hi
    by_cases hr : i ∈ v.R
    · refine mem_filter.mpr ⟨hr,?_⟩
      intro eq
      simp [feeAt,hr,priorFee,eq] at z
    simp [feeAt,hr] at z
  have sel (i) (hi : i ∈ s) : ∃ a ∈ (exactSnapshot v).keep,
      blockId v a = blockId v i ∧ feeAt v i ≤ feeAt v a :=
    (premiumSelection v).choose_spec.2.2 i (mem i hi)
  choose! f hf h using sel
  have inj : Set.InjOn f (↑s) := by
    intro i hi a ha e
    apply distinct hi ha
    rw [←(h i hi).1,←(h a ha).1,e]
  have sub : s.image f ⊆ (exactSnapshot v).keep := image_subset_iff.mpr hf
  have le := prod_le_prod_of_subset_of_one_le (f:=feeAt v) sub
    (fun i _ => zero_le_one.trans (feeAt_one v i)) (fun i _ _ => feeAt_one v i)
  rw [prod_image inj] at le
  exact (prod_le_prod (fun i _ => zero_le_one.trans (feeAt_one v i))
    (fun i hi => (h i hi).2)).trans le

theorem feeUpper (hn : 0<n) {v : Population k n j x} {b y : Bucket n} (g : generated v b)
    (hit : history v.H y) (s : Finset (Fin n))
    (extra : ∀ i ∈ s, 1 < rawFactor k x (y i) j (v.r i))
    (distinct : Set.InjOn (fun i => (v.r i-1)/4) (↑s)) :
    (leave v (exactSnapshot v).keep).cost ≤
      (∏ i, rawFactor k x (y i) j (v.r i)) / ∏ i ∈ s, rawFactor k x (y i) j (v.r i) := by
  simp_rw [← actualFactor g hit] at extra ⊢
  rw [leave_cost]
  exact div_le_div_of_nonneg_left (prod_nonneg fun i _ => zero_le_one.trans (feeAt_one v i))
    (prod_pos fun i _ => zero_lt_one.trans_le (feeAt_one v i)) (feeLower hn v s extra distinct)

#print axioms feeUpper
#print axioms actualFactor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
