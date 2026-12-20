import Uniform2754IncompleteWaveKeys
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)

structure BlockIndex (n : ℕ) where
  G : Group
  a : ℕ
  good : Bool
  m : ℕ
  v : Mon
  x : ℕ
  y : ℕ
  E : Finset (Fin n)
  F : Finset (Fin n)
  X : Finset (Fin n)
  i : ℕ

structure BlockIndex.Valid (b : BlockIndex n) (D : WordBlock) (s : Cut)
    (S U : Finset (Fin n)) : Prop where
  group : b.G ∈ D.groups
  size : b.a ∈ range (D.cap+1)
  mask : b.m ∈ range 16
  mon : b.v ∈ b.G.mons b.good b.m b.a
  young : b.x ∈ range (D.cap+1)
  old : b.y ∈ range (D.cap+1)
  ok : eligible D b.G s b.a b.v b.x b.y
  early : b.E ∈ S.powersetCard b.v.e
  late : b.F ∈ U.powersetCard (b.v.j-b.v.e)
  next : b.X ∈ (U \ b.F).powersetCard b.x
  live : b.i ∈ range (b.a+1)

def BlockIndex.fee (b : BlockIndex n) (D : WordBlock) (T : Vec Cut ℚ≥0) (s : Cut) :=
  limitFee D b.G T b.a s.k b.good b.m b.v b.x b.y b.i

variable {ι : Type}

theorem indexedLe (D : WordBlock) (T : Vec Cut ℚ≥0) (s : Cut)
    (S U : Finset (Fin n)) (hs : S.card = s.a) (hu : U.card = s.u)
    (A : Finset ι) (b : ι → BlockIndex n) (p : ι → ℚ≥0)
    (valid : ∀ j ∈ A, (b j).Valid D s S U)
    (bound : ∀ C ⊆ A, ∀ w, (∀ j ∈ C, b j = w) → ∑ j ∈ C, p j ≤ w.fee D T s) :
    ∑ j ∈ A, p j ≤ orders s * stepBlock D T s := by
  let : DecidableEq Group := Classical.typeDecidableEq _
  let : DecidableEq Mon := Classical.typeDecidableEq _
  refine le_trans ?_ (blockNamesLe D T s S U hs hu
    (fun G a good m v x y _ _ _ i => limitFee D G T a s.k good m v x y i)
    (by intros; exact le_rfl))
  unfold blockNames
  refine byList A _ (fun j => (b j).G) p _ (fun j hj => (valid j hj).group) ?_
  intro G _ C1 s1 e1
  refine byKey C1 _ (fun j => (b j).a) p _ (fun j hj => (valid j (s1 hj)).size) ?_
  intro a _ C2 s2 e2
  refine byKey C2 _ (fun j => (b j).good) p _ (fun _ _ => mem_univ _) ?_
  intro good _ C3 s3 e3
  refine byKey C3 _ (fun j => (b j).m) p _ (fun j hj => (valid j (s1 (s2 (s3 hj)))).mask) ?_
  intro m _ C4 s4 e4
  refine byList C4 _ (fun j => (b j).v) p _ ?_ ?_
  · intro j hj
    have h := (valid j (s1 (s2 (s3 (s4 hj))))).mon
    rw [e1 j (s2 (s3 (s4 hj))),e3 j (s4 hj),e4 j hj,e2 j (s3 (s4 hj))] at h
    exact h
  intro v _ C5 s5 e5
  refine byKey C5 _ (fun j => (b j).x) p _ (fun j hj => (valid j (s1 (s2 (s3 (s4 (s5 hj)))))).young) ?_
  intro x _ C6 s6 e6
  refine byKey C6 _ (fun j => (b j).y) p _ (fun j hj => (valid j (s1 (s2 (s3 (s4 (s5 (s6 hj))))))).old) ?_
  intro y _ C7 s7 e7
  -- The first seven coordinates fix the transition before any names are chosen.
  have parent : C7 ⊆ A := fun _ h => s1 (s2 (s3 (s4 (s5 (s6 (s7 h))))))
  have params (j) (h : j ∈ C7) :
      (b j).G = G ∧ (b j).a = a ∧ (b j).good = good ∧ (b j).m = m ∧
      (b j).v = v ∧ (b j).x = x ∧ (b j).y = y := by
    have h6 := s7 h
    have h5 := s6 h6
    have h4 := s5 h5
    have h3 := s4 h4
    have h2 := s3 h3
    exact ⟨e1 j (s2 h2),e2 j h2,e3 j h3,e4 j h4,e5 j h5,e6 j h6,e7 j h⟩
  rcases C7.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty]; exact zero_le
  have ok := (valid j (parent hj)).ok
  obtain ⟨g0,a0,_,_,v0,x0,y0⟩ := params j hj
  rw [g0,a0,v0,x0,y0] at ok
  rw [if_pos ok]
  unfold namedSum
  refine byKey C7 _ (fun j => (b j).E) p _ ?_ ?_
  · intro j hj
    have h := (valid j (parent hj)).early
    rw [e5 j (s6 (s7 hj))] at h
    exact h
  intro E _ C8 s8 e8
  refine byKey C8 _ (fun j => (b j).F) p _ ?_ ?_
  · intro j hj
    have h := (valid j (parent (s8 hj))).late
    rw [e5 j (s6 (s7 (s8 hj)))] at h
    exact h
  intro F _ C9 s9 e9
  refine byKey C9 _ (fun j => (b j).X) p _ ?_ ?_
  · intro j hj
    have h := (valid j (parent (s8 (s9 hj)))).next
    rw [e9 j hj,e6 j (s7 (s8 (s9 hj)))] at h
    exact h
  intro X _ C10 s10 e10
  refine byKey C10 _ (fun j => (b j).i) p _ ?_ ?_
  · intro j hj
    have h := (valid j (parent (s8 (s9 (s10 hj))))).live
    rw [(params j (s8 (s9 (s10 hj)))).2.1] at h
    exact h
  intro i _ C11 s11 e11
  have last : C11 ⊆ C7 := fun _ h => s8 (s9 (s10 (s11 h)))
  refine bound C11 (Subset.trans last parent) ⟨G,a,good,m,v,x,y,E,F,X,i⟩ ?_
  intro l hl
  obtain ⟨g1,a1,b1,m1,v1,x1,y1⟩ := params l (last hl)
  have h10 := s11 hl
  have h9 := s10 h10
  calc
    b l = BlockIndex.mk (b l).G (b l).a (b l).good (b l).m (b l).v
        (b l).x (b l).y (b l).E (b l).F (b l).X (b l).i := rfl
    _ = _ := by rw [g1,a1,b1,m1,v1,x1,y1,e8 l (s9 h9),e9 l h9,e10 l h10,e11 l hl]

#print axioms indexedLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
