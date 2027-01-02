import Uniform2754ChainRepairPhysicalPartition
import Uniform2754ChainRepairPhysicalBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
variable {j i h : ℕ} {y : Ticket}

theorem floorRule (k : Fin 3) (j i : ℕ) (below : i < Return.floor k j) :
    Event.width k * 2^(j+1+i) ≤ 1024 := by
  rw [show j+1+i=j+i+1 by omega]
  apply Return.cutoff
  unfold Return.floor at *
  omega

theorem noEarly (b : Bucket n) (a : Fin n) (v : ℤ)
    (hit : (firstFrame k y j).marker (Event.tapes k b) (j+1) i v a) :
    Return.floor k j ≤ i := by
  by_contra! u
  have scale := floorRule k j i u
  have p := Return.rootBound k (b a) (j+1+i) |>.trans_le scale
  rw [pow_add,←mul_assoc] at scale
  have r := Nat.mul_le_mul_right (2^i) (Return.siblingBound k y j)
  have w := r.trans scale
  have d : size i * (↑(firstFrame k y j).site.val + 1) ≤ 1024 := by
    rw [mul_comm,size];exact_mod_cast w
  have s : 0 ≤ size i * (↑(firstFrame k y j).site.val) :=
    mul_nonneg (by unfold size;positivity) (by positivity)
  rw [mul_add,mul_one] at d
  obtain ⟨l,m,o⟩ := hit
  change (firstFrame k y j).atSite i ((Event.path k (b a)).site (j+1+i)) (1024+v) at o
  unfold FrameOf.atSite Geometry.same orient at o
  split at o <;> omega

theorem narrow (D : Band (Cover.Mark (Fin n))) (s : ℤ)
    (width : ∀ a,D.allowed a → D.right a ≤ D.left a + s)
    {l r z : ℤ} {xs : List (Cover.Mark (Fin n))} (t : D.Trail 0 z l r xs) :
    z ≤ r + xs.length * s := by
  induction t with
  | done => simp
  | @take l r a xs u _ _ ih =>
    have h := width a u.1
    have p := u.2.1
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

theorem minWidth {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (e : realization k y j h b xs) :
    size h ≤ (xs.length:ℤ) * size (h-Return.floor k j) := by
  refine (narrow _ (size (h-Return.floor k j)) ?_ e).trans (by rw [zero_add])
  rintro ⟨i,v,a⟩ ⟨ih,hit⟩
  change i<h at ih
  have bound := noEarly b a v (j:=j) (k:=k) (y:=y) (i:=i) hit
  have d := size_mono (by omega : h-i ≤ h-Return.floor k j)
  rw [show h-i=h-i-1+1 by omega,size_succ] at d
  change Cover.R h i v ≤ Cover.L h i v + _
  refine (min_le_right _ _).trans (le_trans ?_ (add_le_add_left (le_max_right _ _) _))
  rw [add_mul,sub_mul,one_mul]
  omega
end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
variable {j i h : ℕ} {y : Ticket}

theorem strictWidth {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (e : realization k y j h b xs) :
    size h < (xs.length:ℤ) * size (h-Return.floor k j) := by
  unfold realization Complete at e
  suffices ∀ start:ℤ,start=0 →
      (Cover.profile (firstFrame k y j) (Event.tapes k b) (j+1) h).Trail 0 (size h) (-1) start xs →
      size h < (xs.length:ℤ) * size (h-Return.floor k j) from this 0 rfl e
  clear e
  intro start hs chain
  cases chain with
  | done => have p:=size_pos h;omega
  | @take _ start u xs z _ t =>
    have early := noEarly b u.key u.x (j:=j) (k:=k) (y:=y) (i:=u.i) z.1.2
    have before : u.i<h := z.1.1
    subst start
    have first : Cover.L h u.i u.x ≤ 0 := z.2.1
    have small : u.x ≤ 0 := by
      by_contra! pos
      have d := Int.mul_pos (by omega : 0 < 2*u.x-1) (size_pos (h-u.i-1))
      exact (not_le.mpr d) ((le_max_right _ _).trans first)
    have cap : size (h-u.i-1) < size (h-Return.floor k j) := by
      have m := size_mono (by omega : h-u.i ≤ h-Return.floor k j)
      rw [show h-u.i=h-u.i-1+1 by omega,size_succ] at m
      have o := size_pos (h-u.i-1)
      omega
    have z0 : u.x=0 := le_antisymm small z.1.2.1
    have smallFirst : Cover.R h u.i u.x < size (h-Return.floor k j) := by
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      simpa [z0] using cap
    have rest := narrow _ (size (h-Return.floor k j)) (by
      rintro ⟨i,v,a⟩ ⟨ih,hit⟩
      change i<h at ih
      have bound := noEarly b a v (j:=j) (k:=k) (y:=y) (i:=i) hit
      have d := size_mono (by omega : h-i ≤ h-Return.floor k j)
      rw [show h-i=h-i-1+1 by omega,size_succ] at d
      change Cover.R h i v ≤ Cover.L h i v + _
      refine (min_le_right _ _).trans (le_trans ?_ (add_le_add_left (le_max_right _ _) _))
      rw [add_mul,sub_mul,one_mul]
      omega) t
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply lt_of_le_of_lt rest
    rw [add_comm]
    exact add_lt_add_right smallFirst _

theorem threshold {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (e : realization k y j h b xs) :
    2^(Return.floor k j) < xs.length := by
  have pos := size_pos h
  have width := strictWidth e
  have v : 0 < xs.length := by
    by_contra! empty
    simp [Nat.eq_zero_of_le_zero empty] at width
    omega
  have mark := List.get_mem xs ⟨0,v⟩
  have u := (Cover.Band.Trail.after _ e _ mark).1
  have a := noEarly b _ _ (k:=k) (j:=j) (y:=y) u.2
  have bound := a.trans u.1.le
  have law : size h = size (Return.floor k j) * size (h-Return.floor k j) := by
    rw [←size_add,Nat.add_sub_of_le bound]
  rw [law] at width
  have d := lt_of_mul_lt_mul_right width (show 0 ≤ size (h-Return.floor k j) by unfold size;positivity)
  unfold size at d
  exact_mod_cast d

end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Return.OrbitBill

def excluded (k : Fin 3) (n j : ℕ) (m : Fin 9) : Prop :=
  (if m.val<8 then m.val+3 else n+2) ≤ 2^(Return.floor k j)

theorem empty {j : ℕ} {m : Fin 9} (c : excluded k n j m) :
    piece k n j m = 0 := by
  have no (b : Bucket n) (x : Ticket) :
      ¬completeClass j (span j) (span_le j) m k n b x := by
    intro e
    have count := counted k n j _ (span_le j) x b m e
    rw [selected,dif_pos e.1] at count
    obtain ⟨w,_,_⟩ := (physicalShapes k n j _ x b e.1 (span_le j)).choose_spec
    have lower := threshold (y:=x) (j:=j) (k:=k) (b:=b) w
    have upper := atMostLoad w (span_le j)
    unfold excluded at c
    split at c
    next hm => exact (not_le_of_gt lower) ((count.2.1 hm).le.trans c)
    exact (not_le_of_gt lower) (upper.trans c)
  simp [piece,occurrenceCost,Masks.ind,no,avgConst]

theorem noCharge {j : ℕ} {m : Fin 9} (hi : j<44) (c : excluded k n j m) :
    tested k n j hi m 0 :=
  .inr (empty c).le

end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Return Paths
variable {j i t : ℕ} {v : ℤ}

theorem away (m : Partial.markAt a w i j v) (small : j≤7)
    {z : ℤ} (cheap : z≤767) :
    ¬closeTo (a.site (i+1+j)) (w.site (i+1+j)) z := by
  rintro ⟨d,l,u,e⟩
  obtain ⟨l0,u0,m0⟩ := m
  obtain ⟨z',v0,v1,p⟩ := Partial.positionCone w i j
  have sm := size_mono small
  change size j ≤ 128 at sm
  change (Partial.frame w i).atSite j (a.site (i+1+j)) (1024+v) at m0
  unfold FrameOf.atSite orient Geometry.same at m0 p
  unfold Geometry.same at e
  split at m0 <;> split at p <;> first | contradiction | omega

theorem quiet (m : Partial.markAt a w i j v) (before : t < i) (lag : i+j≤t+8) :
    (¬ Pair (a.site t) (Sibling w t)) ∧
    ∀ b,¬Pair (a.site (t+1)) (step (Sibling w t) b) := by
  constructor
  · intro p
    have q : closeTo (a.site (t+1)) (w.site (t+1)) 2 := by
      rw [a.follows,w.follows]
      exact nearOther (nearChild (Return.samePoint _) _ _) p _
    have z := nearPath q (i+1+j-(t+1))
    rw [Nat.add_sub_of_le (by omega : t+1 ≤ i+1+j)] at z
    refine away m (by omega) ?_ z
    have l := size_mono (by omega : i+1+j-(t+1)≤8)
    change size (i+1+j-(t+1)) ≤ 256 at l
    omega
  intro b p
  have q : closeTo (a.site (t+1+1)) (w.site (t+1+1)) 4 := by
    have w1 : closeTo (Sibling w t) (w.site (t+1)) 1 := by
      rw [Path.follows]
      exact nearChild (Return.samePoint _) _ _
    rw [a.follows,w.follows]
    exact nearOther (nearChild w1 b _) p _
  have z := nearPath q (i+1+j-(t+1+1))
  rw [Nat.add_sub_of_le (by omega : t+1+1 ≤ i+1+j)] at z
  refine away m (by omega) ?_ z
  have l := size_mono (by omega : i+1+j-(t+1+1)≤7)
  change size (i+1+j-(t+1+1)) ≤ 128 at l
  omega

theorem rosterQuiet {h : ℕ} {b : Bucket n} {y : Ticket} {xs : List (Cover.Mark (Fin n))}
    (e : realization k y i h b xs) (hh : h≤11) (before : t < i) (lag : i+xs.length≤t+10)
    {u : Fin n} (hu : u∈owners xs) :
    (¬ Pair ((Event.path k (b u)).site t) (Sibling (Event.path k y) t)) ∧
    ∀ z,¬Pair ((Event.path k (b u)).site (t+1)) (step (Sibling (Event.path k y) t) z) := by
  obtain ⟨hm,hk,_⟩ := headSpec u hu
  have me := (Cover.Band.Trail.after _ e _ hm).1.2
  have d := Cover.levels e hh _ hm
  rw [hk] at me
  exact quiet (j:=(heads xs u).i) (v:=(heads xs u).x) me before (by omega)
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
