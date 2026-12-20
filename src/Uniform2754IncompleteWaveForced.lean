import Uniform2754IncompleteTerminalLedgerExists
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
open Terminal
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}

def incoming (k : Fin 3) (r : Ticket) (b : Bucket n) :=
  univ.filter fun i => (Event.path k (b i)).site 36 = (Event.path k r).site 36

structure Forced (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) : Prop where
  pass : passes 36 k r b s
  keep : incoming k r b ⊆ s
  needed : ∀ i ∈ s, i ∉ incoming k r b → ¬passes 36 k r b (s.erase i)

theorem liftPass {t : Finset (Fin n)} (ok : passes 36 k r b s) (sub : s ⊆ t) :
    passes 36 k r b t := by
  constructor
  · intro a
    obtain ⟨i,m,h⟩ := ok.1 a
    exact ⟨i,sub m,h⟩
  intro j lo hi
  rcases ok.2 j lo hi with ⟨i,m,h⟩ | ⟨xs,h,z⟩
  · exact .inl ⟨i,sub m,h⟩
  exact .inr ⟨xs,h,fun a ha => sub (z a ha)⟩

theorem incomingContact {i : Fin n} (m : i ∈ incoming k r b) :
    contact k 36 r (b i) ⟨0,0,readBits (b i) 36 10⟩ := by
  obtain ⟨len,ok⟩ := readBitsOk (b i) 36 10
  refine ⟨⟨by dsimp;decide,by dsimp;omega,Or.inl ⟨rfl,rfl⟩⟩,?_,ok⟩
  change (face k 36 r).atSite 0 ((Event.path k (b i)).site 36) 0
  rw [(mem_filter.mp m).2]
  exact (face k 36 r).zeroSite

theorem forceIncoming (regular : Event.regular k b r) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ Forced k r b s ∧
      ∀ i ∈ s, ∃ v, firstContact k 36 r (b i) v := by
  obtain ⟨S,_,h,cs⟩ := Terminal.select (B := 36) (by decide) regular
  let I := incoming k r b
  let A := (S ∪ I).powerset.filter (fun t => I ⊆ t ∧ passes 36 k r b t)
  have ne : A.Nonempty := ⟨S ∪ I,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    subset_union_right,liftPass h.1 subset_union_left⟩⟩
  obtain ⟨s,m,least⟩ := exists_min_image A Finset.card ne
  obtain ⟨p,hI,pass⟩ := mem_filter.mp m
  have sub := mem_powerset.mp p
  obtain ⟨i,hi,_⟩ := pass.1 0
  refine ⟨s,⟨i,hi⟩,⟨pass,hI,?_⟩,?_⟩
  · intro j hj out bad
    have inc : I ⊆ s.erase j := fun a ha =>
      mem_erase.mpr ⟨fun eq => out (eq ▸ ha),hI ha⟩
    exact (not_le.mpr (card_erase_lt_of_mem hj)) (least _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),inc,bad⟩))
  intro j hj
  rcases mem_union.mp (sub hj) with a|a
  · exact cs j a
  exact chooseFirst (incomingContact a)

theorem Forced.core (ok : Forced k r b s) :
    ∃ t ⊆ s, Terminal.needed 36 k r b t ∧ s \ incoming k r b ⊆ t := by
  let C := s.powerset.filter (passes 36 k r b)
  have ne : C.Nonempty :=
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ok.pass⟩⟩
  obtain ⟨t,m,least⟩ := exists_min_image C Finset.card ne
  obtain ⟨p,h⟩ := mem_filter.mp m
  have sub := mem_powerset.mp p
  refine ⟨t,sub,⟨h,?_⟩,?_⟩
  · intro i hi bad
    exact (not_le.mpr (card_erase_lt_of_mem hi)) (least _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩))
  intro i hi
  obtain ⟨a,d⟩ := mem_sdiff.mp hi
  by_contra out
  exact ok.needed i a d (liftPass h fun j hj =>
    mem_erase.mpr ⟨fun eq => out (eq ▸ hj),sub hj⟩)

#print axioms forceIncoming
#print axioms Forced.core
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
