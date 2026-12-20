import Uniform2754IncompleteWaveRouteBill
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
open _root_.Uniform2754.IncompleteRows (Roots)
namespace Itinerary
variable {k : Fin 3} {B : ℕ} {R : Roots}

def stem (B : ℕ) (e : Shape n) := e.1.take (44-B)

theorem stemEq (stop : B ≤ 32) (k : Fin 3) (s L : Finset (Fin n))
    (r : Ticket) (b : Bucket n) :
    stem B (snapshot k B s L r b) = readBits r B (44-B) := by
  change (readBits r B (46-B)).take (44-B) = _
  rw [splitTarget (by omega : B ≤ 44)]
  simpa only [(readBitsOk _ _ _).1] using
    List.take_left (l₁ := readBits r B (44-B)) (l₂ := readBits r 44 2)

theorem dropEq (stop : B ≤ 32) (r : Ticket) :
    (readBits r B (44-B)).drop (36-B) = readBits r 36 8 := by
  rw [show 44-B = (36-B)+8 by omega,splitRead,show B+(36-B) = 36 by omega]
  simpa only [(readBitsOk _ _ _).1] using
    List.drop_left (l₁ := readBits r B (36-B)) (l₂ := readBits r 36 8)

abbrev Packet (n : ℕ) := Itinerary n × Shape n

def offer (k : Fin 3) (B : ℕ) (p : Packet n) :=
  snapOffer k B p.1.own p.1.late (p.1.matched k B) (p.1.weight B) p.2

def occurs (k : Fin 3) (B : ℕ) (p : Packet n) :=
  ∃ r b, p.1.matched k B r b ∧ snapshot k B p.1.own p.1.late r b = p.2

def Refinements (R : Roots) (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (A : Finset (Packet n)),
    (∀ p ∈ A, occurs k B p ∧ p.1 = i ∧ stem B p.2 = bs) →
    (∑ p ∈ A, (offer k B p).amount i.own) ≤ (1 / 2^(44-B) : ℚ) * i.price R B

theorem fixedStem (ok : Terminal.Rates R) (check : SeedChecks) (branch : B = 28 ∨ B = 32)
    (small : n ≤ 28) (bound : Refinements R k n B)
    (s L : Finset (Fin n)) (bs : List Bool) (A : Finset (Packet n))
    (h : ∀ p ∈ A, occurs k B p ∧ p.1.own = s ∧ p.1.late = L ∧ stem B p.2 = bs) :
    (∑ p ∈ A, (offer k B p).amount s) ≤
      (1 / 2^(44-B) : ℚ) * bill B (s.card-L.card) L.card := by
  let _ : DecidableEq (Itinerary n) := Classical.typeDecidableEq _
  let D := A.image Prod.fst
  have stop : B ≤ 32 := by omega
  have val (i) (hi : i ∈ D) : i.Ready B (bs.drop (36-B)) (s \ L) L := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨r,b,m,e⟩,own,late,eq⟩ := h p hp
    rw [←e,stemEq stop] at eq
    have d : Disjoint p.1.first.late p.1.first.early := (p.1.valid m).2.2.symm
    rw [←eq,dropEq stop,←late,←own,Itinerary.own,Itinerary.late,union_comm,
      union_sdiff_cancel_left d]
    exact ready small m
  have sub : L ⊆ s ∨ A = ∅ := by
    rcases A.eq_empty_or_nonempty with e|⟨p,hp⟩
    · exact Or.inr e
    obtain ⟨_,a,b,_⟩ := h p hp
    rw [←a,←b]
    exact Or.inl subset_union_right
  rcases sub with sub|e
  · have price := priceLe ok check branch small D val
    rw [card_sdiff_of_subset sub] at price
    have maps (p) (hp : p ∈ A) : Prod.fst p ∈ D := mem_image_of_mem _ hp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (NNRat.cast_le.mpr price) (by positivity))
    rw [←sum_fiberwise_of_maps_to maps,NNRat.cast_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨p,hp,eq⟩ := mem_image.mp hi
    have own : i.own = s := eq ▸ (h p hp).2.1
    rw [←own]
    refine bound i bs _ ?_
    intro q hq
    obtain ⟨m,d⟩ := mem_filter.mp hq
    exact ⟨(h q m).1,d,(h q m).2.2.2⟩
  rw [e,sum_empty]
  positivity

#print axioms fixedStem
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
