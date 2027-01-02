import Uniform2754OrdinaryHistoryProbeSeamCharge
import Uniform2754OrdinaryHistoryProbeOneMore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def eval : List (X → ℚ) → Finset B → ℚ
  | [],S => if S=∅ then 1 else 0
  | p::ps,S => ∑ x,p x * eval ps (S \ hit x)

def cut (q : B) (p : X → ℚ) (x : X) := if q ∈ hit x then 0 else p x

def Good (m : ℕ) (p : X → ℚ) :=
  (∀ x,x ≠ d → 0 ≤ p x) ∧
    ∀ S : Finset B,S.card ≤ m → 0 ≤ ∑ x,if ∀ q ∈ S,q ∉ hit x then p x else 0

theorem perm {L K : List (X → ℚ)} (h : List.Perm L K) (S : Finset B) :
    eval hit L S = eval hit K S := by
  induction h generalizing S with
  | nil => rfl
  | cons _ _ ih => simp only [eval,ih]
  | swap x y L =>
    simp only [eval,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have e : (S \ hit b) \ hit a = (S \ hit a) \ hit b := by ext;simp;tauto
    rw [e,mul_left_comm]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

theorem dropTest (L : List (X → ℚ)) (S : Finset B) (q : B) :
    eval hit L S - eval hit L (insert q S) = eval hit (L.map (cut hit q)) S := by
  induction L generalizing S with
  | nil => simp [eval]
  | cons p L ih =>
    rw [eval,eval,List.map_cons,eval,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : q ∈ hit x
    · have eq : insert q S \ hit x = S \ hit x := by ext; simp; grind
      rw [eq,cut,if_pos hx,sub_self,zero_mul]
    have eq : insert q S \ hit x = insert q (S \ hit x) := by ext; simp; grind
    rw [eq,←mul_sub,ih,cut,if_neg hx]

theorem Good.weaken {p : X → ℚ} {n m : ℕ} (h : Good hit d m p)
    (e : n ≤ m) : Good hit d n p :=
  ⟨h.1,fun T b => h.2 T (b.trans e)⟩

theorem Good.restrict {p : X → ℚ} {n : ℕ} (h : Good hit d (n+1) p)
    (q : B) : Good hit d n (cut hit q p) := by
  constructor
  · intro x hx
    unfold cut
    split
    · exact le_rfl
    exact h.1 x hx
  intro S hs
  have v := h.2 (insert q S) ((card_insert_le _ _).trans (by omega))
  refine v.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  by_cases hx : q ∈ hit x <;> simp [cut,hx]

end Signed
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

theorem middle (L : List (X → ℚ)) (p : X → ℚ) (K : List (X → ℚ)) :
    List.Perm (L ++ p::K) (p::(L++K)) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons a L ih => exact (List.Perm.cons a ih).trans (List.Perm.swap _ _ _)

def Pos (n : ℕ) := ∀ (L : List (X → ℚ)),L.length ≤ n →
  (∀ p ∈ L,Good hit d n p) → ∀ S,0 ≤ eval hit L S

theorem switchCut {n : ℕ} (prev : Pos hit d n) (dark : hit d=∅)
    (q : B) (L K : List (X → ℚ)) (len : L.length + K.length ≤ n+1)
    (a : ∀ p ∈ L,Good hit d (n+1) p) (b : ∀ p ∈ K,Good hit d n p) (S : Finset B) :
    eval hit (L.map (cut hit q) ++ K) S ≤ eval hit (L ++ K) S := by
  induction L generalizing K with
  | nil => exact le_rfl
  | cons p L ih =>
    have G := a p (by simp)
    have H : ∀ r ∈ L,Good hit d (n+1) r := fun r hr => a r (by simp [hr])
    have v : ∀ r ∈ cut hit q p :: K,Good hit d n r := by
      intro r hr
      rcases List.mem_cons.mp hr with h|h
      · subst r;exact G.restrict hit d q
      exact b r h
    simp only [List.length_cons] at len
    have c := ih (cut hit q p::K) (by simp;omega) H v
    rw [perm hit (middle _ _ _),perm hit (middle L _ _)] at c
    rw [List.map_cons,List.cons_append,List.cons_append]
    refine c.trans ?_
    rw [eval,eval]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_right
    · unfold cut
      split
      · rename_i h
        exact G.1 x (by intro e;rw [e,dark] at h;exact notMem_empty _ h)
      exact le_rfl
    apply prev (L++K) (by rw [List.length_append];omega)
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact (H r h).weaken hit d (by omega)
    exact b r h

theorem emptyRate (L : List (X → ℚ)) :
    eval hit L ∅ = (L.map fun p => ∑ x,p x).prod := by
  induction L with
  | nil => simp [eval]
  | cons p L ih => simp [eval,ih,sum_mul]

theorem positive (dark : hit d=∅) (n : ℕ) : Pos hit d n := by
  induction n with
  | zero =>
    intro L len _ S
    have e : L=[] := by simpa using len
    subst L
    rw [eval]
    split <;> norm_num
  | succ n ih =>
    intro L len g S
    rcases S.eq_empty_or_nonempty with e|⟨q,hq⟩
    · rw [e,emptyRate]
      apply List.prod_nonneg
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      simpa using (g p hp).2 ∅ (by simp)
    have h := switchCut hit d ih dark q L [] (by simpa using len) g (by simp) (S.erase q)
    simp only [List.append_nil] at h
    have e := dropTest hit L (S.erase q) q
    rw [insert_erase hq] at e
    rw [←e] at h
    linarith

end Signed
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

theorem mono (dark : hit d=∅) (L : List (X → ℚ)) {n : ℕ} (len : L.length ≤ n)
    (g : ∀ p ∈ L,Good hit d (n+1) p) : Antitone (eval hit L) := by
  intro T S sub
  have low (q : B) (U : Finset B) : eval hit L (insert q U) ≤ eval hit L U := by
    rw [←sub_nonneg,dropTest]
    apply positive hit d dark n _ (by simpa using len)
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact (g r hr).restrict hit d q
  have aux (U : Finset B) : eval hit L (U ∪ T) ≤ eval hit L T := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert q U _ ih =>
      rw [insert_union]
      exact (low q _).trans ih
  simpa [union_eq_left.mpr sub] using aux S

def Lift (p q : X → ℚ) :=
  (∀ x,0 ≤ p x) ∧ (∑ x,p x) ≤ ∑ x,q x ∧ ∀ x,x ≠ d → p x ≤ q x

theorem raise (dark : hit d=∅) (L : List (X → ℚ)) {n : ℕ} (len : L.length ≤ n)
    (g : ∀ p ∈ L,Good hit d (n+1) p) {p q : X → ℚ} (e : Lift d p q) (S : Finset B) :
    eval hit (p::L) S ≤ eval hit (q::L) S := by
  have eq (r : X → ℚ) : eval hit (r::L) S =
      (∑ x,r x) * eval hit L S + ∑ x,r x * (eval hit L (S \ hit x) - eval hit L S) := by
    simp_rw [eval,mul_sub,sum_sub_distrib,←sum_mul]
    ring
  rw [eq p,eq q]
  apply add_le_add (mul_le_mul_of_nonneg_right e.2.1
    (positive hit d dark n L len (fun i hi => (g i hi).weaken hit d (by omega)) S))
  apply sum_le_sum
  intro x _
  by_cases h : x=d
  · simp [h,dark]
  exact mul_le_mul_of_nonneg_right (e.2.2 x h)
    (sub_nonneg.mpr (mono hit d dark L len g (sdiff_subset)))

theorem replaceAll (dark : hit d=∅) {n : ℕ} {L K : List (X → ℚ)}
    (e : List.Forall₂ (Lift d) L K) (len : K.length ≤ n)
    (g : ∀ p ∈ K,Good hit d n p) (S : Finset B) :
    eval hit L S ≤ eval hit K S := by
  induction e generalizing S with
  | nil => exact le_rfl
  | @cons p q L K a _ ih =>
    rw [List.length_cons] at len
    have h : ∀ r ∈ K,Good hit d n r := fun r hr => g r (by simp [hr])
    refine le_trans (b:=eval hit (p::K) S) ?_ (raise hit d dark K le_rfl
      (fun r hr => (h r hr).weaken hit d len) a S)
    rw [eval,eval]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih (by omega) h _) (a.1 x)

end Signed
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def signed [DecidableEq X] (u : X → ℚ) (M b : ℚ) (x : X) :=
  b * u x + if x=d then M-b else 0

variable [DecidableEq X]
theorem total (u : X → ℚ) (one : ∑ x,u x=1) (M b : ℚ) :
    ∑ x,signed d u M b x = M := by
  simp [signed,sum_add_distrib,←mul_sum,one]

theorem above {p u : X → ℚ} {M b : ℚ} (low : ∀ x,0 ≤ p x) (one : ∑ x,u x=1)
    (mass : ∑ x,p x ≤ M) (cap : ∀ x,x ≠ d → p x ≤ b*u x) :
    Lift d p (signed d u M b) := by
  refine ⟨low,?_,?_⟩
  · rw [total d u one]
    exact mass
  intro x h
  simpa [signed,h] using cap x h

theorem goodCap {u : X → ℚ} {M b : ℚ} {n : ℕ} (dark : hit d=∅)
    (low : ∀ x,0 ≤ u x) (one : ∑ x,u x=1) (b0 : 0 ≤ b)
    (support : ∀ S : Finset B,S.card ≤ n →
        b * (∑ x, if ∀ q ∈ S,q ∉ hit x then 0 else u x) ≤ M) :
    Good hit d n (signed d u M b) := by
  constructor
  · intro x hx
    simpa [signed,hx] using mul_nonneg b0 (low x)
  intro S hs
  have v := sub_nonneg.mpr (support S hs)
  rw [←total d u one M b,mul_sum,←sum_sub_distrib] at v
  refine v.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  by_cases hx : x=d
  · simp [hx,dark]
  simp only [signed,if_neg hx,add_zero]
  split <;> simp

end Signed
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def Ready (k : ℕ) : List (X → ℚ) → Prop
  | [] => True
  | p::L => Good hit d (L.length+k) p ∧ Ready k L

theorem Ready.lower {m n : ℕ} (l : n ≤ m) {L : List (X → ℚ)}
    (g : Ready hit d m L) : Ready hit d n L := by
  induction L with
  | nil => trivial
  | cons p L ih => exact ⟨g.1.weaken hit d (by omega),ih g.2⟩

theorem Ready.cutAll {L : List (X → ℚ)} (g : Ready hit d 1 L) (q : B) :
    Ready hit d 0 (L.map (cut hit q)) := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    simp only [List.map_cons,Ready,List.length_map,Nat.add_zero]
    exact ⟨g.1.restrict hit d q,ih g.2⟩

theorem Ready.before (L : List (X → ℚ)) (p : X → ℚ) (K : List (X → ℚ))
    (g : Ready hit d 0 (L ++ p::K)) (q : B) :
    Ready hit d 0 (L.map (cut hit q) ++ K) := by
  induction L with
  | nil => exact g.2
  | cons a L ih =>
    simp only [List.cons_append,Ready,List.length_append,List.length_cons,Nat.add_zero] at g
    simp only [List.map_cons,List.cons_append,Ready,List.length_append,List.length_map,Nat.add_zero]
    exact ⟨(g.1.weaken hit d (by omega : L.length+K.length+1 ≤ _)).restrict hit d q,ih g.2⟩

theorem Ready.atMiddle (L : List (X → ℚ)) (p : X → ℚ) (K : List (X → ℚ))
    (g : Ready hit d 0 (L ++ p::K)) : ∀ x,x ≠ d → 0 ≤ p x := by
  induction L with
  | nil => exact g.1.1
  | cons a L ih => exact ih g.2

theorem Ready.total (L : List (X → ℚ)) (g : Ready hit d 0 L) :
    0 ≤ eval hit L ∅ := by
  rw [emptyRate]
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons,List.prod_cons]
    have e := g.1.2 ∅ (by simp)
    exact mul_nonneg (by simpa using e) (ih g.2)

end Signed
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def Safe (n : ℕ) := ∀ (L : List (X → ℚ)),L.length ≤ n →
  Ready hit d 0 L → ∀ S,0 ≤ eval hit L S

theorem switchOrdered {n : ℕ} (prev : Safe hit d n) (dark : hit d=∅)
    (q : B) (L K : List (X → ℚ)) (len : L.length + K.length ≤ n+1)
    (g : Ready hit d 0 (L++K)) (S : Finset B) :
    eval hit (L.map (cut hit q) ++ K) S ≤ eval hit (L ++ K) S := by
  induction L using List.reverseRecOn generalizing K with
  | nil => exact le_rfl
  | append_singleton L p ih =>
    simp only [List.length_append,List.length_singleton] at len
    simp only [List.append_assoc,List.singleton_append] at g
    have t := ih (p::K) (by rw [List.length_cons];omega) g
    simp only [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    refine le_trans ?_ t
    rw [perm hit (middle _ _ _),perm hit (middle _ p _),eval,eval]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_right
    · unfold cut
      split
      · rename_i h
        exact Ready.atMiddle hit d L p K g x
          (by intro e;rw [e,dark] at h;exact notMem_empty _ h)
      exact le_rfl
    exact prev _ (by rw [List.length_append,List.length_map];omega)
      (Ready.before hit d L p K g q) _

theorem safe (dark : hit d=∅) (n : ℕ) : Safe hit d n := by
  induction n with
  | zero =>
    intro L len _ S
    have e : L=[] := by simpa using len
    subst L
    rw [eval]
    split <;> norm_num
  | succ n ih =>
    intro L len g S
    rcases S.eq_empty_or_nonempty with e|⟨q,hq⟩
    · rw [e];exact Ready.total hit d L g
    have h := switchOrdered hit d ih dark q L [] (by simpa using len) (by simpa using g) (S.erase q)
    simp only [List.append_nil] at h
    have e := dropTest hit L (S.erase q) q
    rw [insert_erase hq] at e
    rw [←e] at h
    linarith
end Signed
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

theorem monoOrdered (dark : hit d=∅) (L : List (X → ℚ)) (g : Ready hit d 1 L) : Antitone (eval hit L) := by
  intro T S sub
  have low (q : B) (U : Finset B) : eval hit L (insert q U) ≤ eval hit L U := by
    rw [←sub_nonneg,dropTest]
    exact safe hit d dark _ _ le_rfl (Ready.cutAll hit d g q) _
  have aux (U : Finset B) : eval hit L (U ∪ T) ≤ eval hit L T := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert q U _ ih =>
      rw [insert_union]
      exact (low q _).trans ih
  simpa [union_eq_left.mpr sub] using aux S

theorem raiseOrdered (dark : hit d=∅) (L : List (X → ℚ)) (g : Ready hit d 1 L) {p q : X → ℚ} (e : Lift d p q) (S : Finset B) :
    eval hit (p::L) S ≤ eval hit (q::L) S := by
  have eq (r : X → ℚ) : eval hit (r::L) S =
      (∑ x,r x) * eval hit L S + ∑ x,r x * (eval hit L (S \ hit x) - eval hit L S) := by
    simp_rw [eval,mul_sub,sum_sub_distrib,←sum_mul]
    ring
  rw [eq p,eq q]
  apply add_le_add (mul_le_mul_of_nonneg_right e.2.1
    (safe hit d dark _ L le_rfl (Ready.lower hit d (by decide : 0 ≤ 1) g) S))
  apply sum_le_sum
  intro x _
  by_cases h : x=d
  · simp [h,dark]
  exact mul_le_mul_of_nonneg_right (e.2.2 x h)
    (sub_nonneg.mpr (monoOrdered hit d dark L g (sdiff_subset)))


theorem ordered (dark : hit d=∅) {L K : List (X → ℚ)}
    (e : List.Forall₂ (Lift d) L K) (g : Ready hit d 1 K) (S : Finset B) :
    eval hit L S ≤ eval hit K S := by
  induction e generalizing S with
  | nil => exact le_rfl
  | @cons p q L K a _ ih =>
    refine le_trans (b:=eval hit (p::K) S) ?_ (raiseOrdered hit d dark K g.2 a S)
    rw [eval,eval]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih g.2 _) (a.1 x)

theorem special (dark : hit d=∅) {L K : List (X → ℚ)}
    (e : List.Forall₂ (Lift d) L K) (g : Ready hit d 1 K)
    {p q : X → ℚ} (ex : Lift d p q) (S : Finset B) :
    eval hit (p::L) S ≤ eval hit (q::K) S := by
  refine le_trans (b:=eval hit (p::K) S) ?_ (raiseOrdered hit d dark K g ex S)
  rw [eval,eval]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ordered hit d dark e g _) (ex.1 x)

end Signed
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {B : Type} [DecidableEq B] {R : Finset Point} {D : ℚ}

structure Reach (R : Finset Point) (hit : Report R → Finset B) where
  common : Finset R
  extra : B → Finset R
  fixed : common.card ≤ 32
  localBound : ∀ q,(extra q).card ≤ 6
  dark : hit none = ∅
  support : ∀ a : Atom R,∀ b ∈ hit (some a),a.1 ∈ common ∨ a.1 ∈ extra b

theorem pointMass (D : ℚ) (s : R) :
    (∑ y : Pattern s.val,model R D (some ⟨s,y⟩))=1/D := by
  simp only [model,sum_const,card_univ,nsmul_eq_mul,Pattern]
  rw [Fintype.card_prod,PhysicalRanks.cardColumn]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [mul_comm (1020:ℚ),mul_div_cancel₀ _ (by positivity)]

variable {hit : Report R → Finset B} (r : Reach R hit)
include r
theorem Reach.compact (S : Finset B) :
    (r.common ∪ S.biUnion r.extra).card ≤ 32+6*S.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add r.fixed ((card_biUnion_le).trans ?_))
  simpa [mul_comm] using (sum_le_sum (s:=S) (fun q _ => r.localBound q))

theorem Reach.cost (hd : 0<D) (cover : R.card ≤ D) (S : Finset B) :
    (∑ x, if ∀ q ∈ S,q ∉ hit x then 0 else model R D x) ≤
       ((32:ℚ)+6*S.card)/D := by
  let T := r.common ∪ S.biUnion r.extra
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [r.dark,notMem_empty,not_false_eq_true,implies_true,if_true,zero_add,add_zero]
  have bound : (∑ s : R, if s ∈ T then 1/D else 0) ≤ ((32:ℚ)+6*S.card)/D := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have e : univ.filter (fun s : R => s ∈ T)=T := by ext;simp
    rw [e,←mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast r.compact S
  refine le_trans (sum_le_sum ?_) bound
  intro s _
  by_cases hs : s ∈ T
  · rw [if_pos hs,←pointMass (R:=R) D s]
    apply sum_le_sum
    intro y _
    split
    · exact modelLow hd cover _
    exact le_rfl
  rw [if_neg hs]
  apply sum_nonpos
  intro y _
  have q : ∀ b ∈ S,b ∉ hit (some ⟨s,y⟩) := by
    intro b hb x
    apply hs
    rcases r.support _ b x with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,hb,h⟩)
  rw [if_pos q]
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
