import Uniform2754ChainRepairPhysicalFloor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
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

#print axioms threshold
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

