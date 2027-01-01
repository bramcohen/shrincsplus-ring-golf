import Uniform2754ChainRepairPhysicalPartition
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
#print axioms minWidth
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

