import Uniform2754ChainRepairPhysicalThreshold
import Uniform2754ChainRepairPhysicalBill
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
section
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

#print axioms noCharge
end Forest.Physical
end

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
#print axioms rosterQuiet
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
