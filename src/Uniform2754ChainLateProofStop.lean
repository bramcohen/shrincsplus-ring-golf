import Uniform2754ChainLateProofPopulation
import Uniform2754ChainLateProofFirst
import Uniform2754ChainLateProofCoarse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def shift (flip : Bool) (z : ℤ) := if flip then -z else z
def pairGap (flip a b c d : Bool) : ℤ :=
  shift flip (2*(((!a).toNat:ℤ)-a.toNat) + b.toNat - (c.toNat:ℤ) + d.toNat - (!b).toNat)

theorem gapCheck : ∀ f a b c d : Bool,
    -4 ≤ pairGap f a b c d ∧ pairGap f a b c d ≤ 4 ∧
    (pairGap (!c) a b c d = 1 → b = a) := by decide +kernel

theorem altBit {s z : Site} {b : Bool} (ne : s ≠ z) (hp : Pair s (Alias29.step z b)) :
    Alias29.step s (!b) = Alias29.step z b := by
  have uniq (c : Bool) (e : Alias29.step z c = Alias29.step s c) : False := by
    apply ne
    apply Fin.ext
    have t := congrArg Fin.val e
    simp only [Alias29.step] at t
    omega
  rcases hp with e|e <;> cases b
  · exact (uniq _ e).elim
  · exact e.symm
  · exact e.symm
  · exact (uniq _ e).elim

theorem pairSite (w y : Path) (t j : ℕ) (b : Bool)
    (ne : y.site (t+1) ≠ Sibling w t)
    (hp : Pair (y.site (t+1)) (Alias29.step (Sibling w t) b)) :
    (releaseFrame w j (t+2)).atSite 0 (y.site (t+2))
      (pairGap (!(w.dir j)) (w.dir t) b (w.dir (t+1)) (y.dir (t+1))) := by
  have key := congrArg Fin.val (altBit ne hp)
  rw [show t+2=t+1+1 by rfl,y.follows]
  unfold FrameOf.atSite releaseFrame
  simp only [orient,size,pow_zero,one_mul,sub_self,add_zero,w.follows]
  simp only [Sibling,Alias29.step] at key
  simp only [Alias29.step,Geometry.same,pairGap,shift]
  split <;> omega
end
noncomputable section
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def directGap (flip a d : Bool) (hit : Bool) : ℤ :=
  shift flip (((!a).toNat:ℤ)-a.toNat + if hit then 0 else (d.toNat:ℤ)-(!d).toNat)

theorem directCheck : ∀ f a d u : Bool,
    -2 ≤ directGap f a d u ∧ directGap f a d u ≤ 2 ∧ directGap (!a) a d u ≠ 1 :=
  by decide +kernel

def directObservation (w y : Path) (t : ℕ) (u : Bool) :=
  if u then y.site (t+1) = Sibling w t
  else Alias29.step (y.site t) (!(y.dir t)) = Sibling w t

theorem directSite (w y : Path) (t j : ℕ) (u : Bool) (obs : directObservation w y t u) :
    (releaseFrame w j (t+1)).atSite 0 (y.site (t+1))
      (directGap (!(w.dir j)) (w.dir t) (y.dir t) u) := by
  unfold FrameOf.atSite releaseFrame
  simp only [orient,size,pow_zero,one_mul,sub_self,add_zero]
  cases u
  · have key := congrArg Fin.val (show Alias29.step (y.site t) (!(y.dir t)) = Sibling w t from obs)
    simp only [Sibling,Alias29.step] at key
    rw [y.follows,w.follows]
    simp only [Alias29.step,Geometry.same,directGap,shift,Bool.false_eq_true,if_false]
    split <;> omega
  · rw [show y.site (t+1) = Sibling w t from obs,Sibling,w.follows]
    simp only [Alias29.step,Geometry.same,directGap,shift,if_true]
    split <;> omega
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

abbrev ChoiceAt (n : ℕ) := (Fin n × Bool) ⊕ (Bool → Fin n)
abbrev Schedule (n j : ℕ) := Fin j → ChoiceAt n

def selected (k : Fin 3) (x : Ticket) (b : Bucket n) (t : ℕ) : ChoiceAt n → Prop
  | .inl (i,u) => directObservation (Event.path k x) (Event.path k (b i)) t u ∧
      (u = false → Event.digits x t ≤ Event.digits (b i) t)
  | .inr p => ¬Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t ∧
      ∀ z, Pair ((Event.path k (b (p z))).site (t+1)) (Alias29.step (Sibling (Event.path k x) t) z)

theorem selectOne {b : Bucket n} (h : prior k j x b) (t : Fin j) :
    ∃ a, selected k x b t.val a := by
  by_cases e : Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t.val
  · rcases e with ⟨i,hi⟩ | ⟨i,hi,cost⟩
    · exact ⟨.inl (i,true),hi,by simp⟩
    · exact ⟨.inl (i,false),hi,fun _ => cost⟩
  have imm := (h.2.2.2 t.val t.isLt).resolve_left e
  unfold Immediate at imm
  choose p hp using imm
  exact ⟨.inr p,e,hp⟩

theorem selectSchedule {b : Bucket n} (h : prior k j x b) :
    ∃ a : Schedule n j, ∀ t, selected k x b t.val (a t) := by
  exact Classical.axiomOfChoice (selectOne h)

def selectedInner (a : Schedule n j) (w : Path) (fallback : Fin n) : Fin n :=
  if h : 0 < j then
    match a ⟨j-1,by omega⟩ with
    | .inl _ => fallback
    | .inr p => p (w.dir (j-1))
  else fallback

theorem innerAt (a : Schedule n j) (w : Path) (fallback : Fin n)
    (t : Fin j) (last : t.val+1 = j) (p : Bool → Fin n) (hp : a t = .inr p) :
    selectedInner a w fallback = p (w.dir t.val) := by
  unfold selectedInner
  rw [dif_pos (by omega),show (⟨j-1,by omega⟩ : Fin j) = t by ext; simp; omega,hp]
  simp only [show j-1=t.val by omega]
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

inductive Logged (a : Schedule n j) (i : Fin n) : ℕ → Prop
  | single (t : Fin j) (u : Bool) (e : a t = .inl (i,u)) : Logged a i (t.val+1)
  | double (t : Fin j) (p : Bool → Fin n) (z : Bool) (e : a t = .inr p) (own : p z = i) :
      Logged a i (t.val+2)

theorem Logged.valid {a : Schedule n j} {i : Fin n} {r : ℕ} (e : Logged a i r) :
    1 ≤ r ∧ r ≤ j+1 := by cases e <;> omega

theorem Logged.release {b : Bucket n} {a : Schedule n j}
    (ok : ∀ t, selected k x b t.val (a t)) (fallback : Fin n) {i : Fin n} {r : ℕ}
    (e : Logged a i r) :
    ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ (releaseFrame (Event.path k x) j r).atSite 0
      ((Event.path k (b i)).site r) d ∧
      (r = j+1 → d = 1 → i = selectedInner a (Event.path k x) fallback) := by
  let w := Event.path k x
  cases e with
  | single t u ha =>
    have h := ok t
    rw [ha,selected] at h
    obtain ⟨lo,up,_⟩ := directCheck (!w.dir j) (w.dir t.val) ((Event.path k (b i)).dir t.val) u
    exact ⟨_,le_trans (by decide : (-4:ℤ) ≤ -2) lo,up.trans (by decide),directSite w (Event.path k (b i)) _ j _ h.1,by omega⟩
  | double t p z ha own =>
    subst i
    have h := ok t
    rw [ha,selected] at h
    have ne : (Event.path k (b (p z))).site (t.val+1) ≠ Sibling w t.val :=
      fun eq => h.1 (.inl ⟨p z,eq⟩)
    let y := Event.path k (b (p z))
    have point := pairSite w y t.val j z ne (h.2 z)
    obtain ⟨lo,up,only⟩ := gapCheck (!w.dir j) (w.dir t.val) z (w.dir (t.val+1)) (y.dir (t.val+1))
    refine ⟨_,lo,up,point,?_⟩
    intro last val
    have eq : t.val+1 = j := by omega
    rw [innerAt a _ fallback t eq p ha]
    apply congrArg p
    apply only
    rw [eq]
    simpa only [eq] using val
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {b : Bucket n} {i : Fin n}

def together (k : Fin 3) (x y : Ticket) (t : ℕ) :=
  (Event.path k y).site t = (Event.path k x).site t

theorem noLast (h : prior k j x b) (same : together k x (b i) j) :
    together k x (b i) (j+1) := by
  have eq : (Event.path k (b i)).dir j = (Event.path k x).dir j := by
    by_contra ne
    have z : (Event.path k (b i)).dir j = !((Event.path k x).dir j) := by
      revert ne
      cases (Event.path k (b i)).dir j <;> cases (Event.path k x).dir j <;> decide
    apply h.2.1
    left
    refine ⟨i,?_⟩
    change (Event.path k (b i)).site (j+1) = Sibling (Event.path k x) j
    rw [Path.follows,z,show (Event.path k (b i)).site j = _ from same]
    rfl
  unfold together at *
  rw [Path.follows,Path.follows,eq,same]

theorem resumeCenter (h : prior k j x b) {l : ℕ} (le : l ≤ j+1)
    (same : together k x (b i) l) :
    together k x (b i) (j+1) ∨
    ∃ t, l ≤ t ∧ t < j ∧ (∀ u, l ≤ u → u ≤ t → together k x (b i) u) ∧
      ¬together k x (b i) (t+1) := by
  by_cases last : together k x (b i) (j+1)
  · exact .inl last
  have bad : ∃ u, l ≤ u ∧ ¬together k x (b i) u := ⟨j+1,le,last⟩
  have spec := Nat.find_spec bad
  have up := Nat.find_min' bad (show l ≤ j+1 ∧ ¬together k x (b i) (j+1) from ⟨le,last⟩)
  have diff : Nat.find bad ≠ l := by
    intro e
    rw [e] at spec
    exact spec.2 same
  let t := Nat.find bad - 1
  have e : Nat.find bad = t+1 := by unfold t; omega
  have before (u : ℕ) (hu : l ≤ u) (ut : u ≤ t) : together k x (b i) u := by
    by_contra z
    have := Nat.find_min' bad ⟨hu,z⟩
    omega
  rw [e] at spec
  refine .inr ⟨t,by omega,?_,before,spec.2⟩
  by_contra ge
  exact last (noLast h (before j (by omega) (by omega)))

def releasedAt (k : Fin 3) (x : Ticket) (j : ℕ) (b : Bucket n)
    (owner i : Fin n) (r : ℕ) (d : ℤ) :=
  1 ≤ r ∧ r ≤ j+1 ∧ -4 ≤ d ∧ d ≤ 4 ∧ ¬together k x (b i) r ∧
    (releaseFrame (Event.path k x) j r).atSite 0 ((Event.path k (b i)).site r) d ∧
    (r=j+1 → d=1 → i=owner)

theorem lastLog (h : prior k j x b) {a : Schedule n j}
    (ok : ∀ t, selected k x b t.val (a t)) (fallback i : Fin n) :
    let owner := selectedInner a (Event.path k x) fallback
    (Event.owner k (b i) ≠ Event.owner k x ∧ ∀ r, ¬Logged a i r) ∨
      together k x (b i) (j+1) ∨
      ∃ r d, releasedAt k x j b owner i r d ∧ ∀ t, Logged a i t → t ≤ r := by
  let L := (range (j+2)).filter (Logged a i)
  have mem (t : ℕ) (g : Logged a i t) : t ∈ L :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g.valid.2),g⟩
  have resume (l : ℕ) (lo : l ≤ j+1) (s : together k x (b i) l)
      (latest : ∀ t, Logged a i t → t ≤ l) :
      together k x (b i) (j+1) ∨
      ∃ r d, releasedAt k x j b (selectedInner a (Event.path k x) fallback) i r d ∧
        ∀ t, Logged a i t → t ≤ r := by
    rcases resumeCenter h lo s with e | ⟨t,lt,tj,prev,neq⟩
    · exact .inl e
    obtain ⟨z,hz⟩ := nearDeparture k x (b i) j t (prev t lt le_rfl) neq
    refine .inr ⟨t+1,_,⟨by omega,by omega,?_,?_,neq,hz,by omega⟩,fun u g => ?_⟩
    · split <;> decide
    · split <;> decide
    · exact (latest u g).trans (by omega)
  by_cases ne : L.Nonempty
  · let r := L.max' ne
    have hit : Logged a i r := (mem_filter.mp (L.max'_mem ne)).2
    have after := fun t g => le_max' L t (mem t g)
    by_cases s : together k x (b i) r
    · exact .inr (resume r hit.valid.2 s after)
    obtain ⟨d,lo,up,site,unique⟩ := Logged.release ok fallback hit
    exact .inr (.inr ⟨r,d,⟨hit.valid.1,hit.valid.2,lo,up,s,site,unique⟩,after⟩)
  have none (t : ℕ) (g : Logged a i t) : False := ne ⟨t,mem t g⟩
  by_cases eq : Event.owner k (b i) = Event.owner k x
  · have init : together k x (b i) 0 := by
      apply Fin.ext
      change (Event.owner k (b i)).val = (Event.owner k x).val
      rw [eq]
    exact .inr (resume 0 (by omega) init (fun t g => (none t g).elim))
  exact .inl ⟨eq,none⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
