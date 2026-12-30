import Uniform2752LargeFirstTapeEval
import Uniform2752LargeFirstAtoms

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Ordering

theorem supported {q : ℕ} (C : ℕ → Finset (Fin q)) (L : Law) (i h : FirstState)
    (m : Fin 15) (inC : i.1.val = (C 0).card) (outC : h.1.val = (C 4).card)
    (arr : m.val = (freshSet C).card)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet C)
    (ok : ∀ l ∈ freshSet C, turn C l ∈ L.support) :
    L.feasible (f.map (turn C)) i h m := by
  unfold Law.feasible
  rw [inC,outC,arr]
  refine ⟨?_,(card_le_card (contains C le_rfl)).trans (card_union_le _ _),?_,?_⟩
  · cases f with
    | none => exact Nat.zero_le _
    | some x => exact card_pos.mpr ⟨x,hf x rfl⟩
  · intro a ha
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ok l (hf l hl)
  · intro empty
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun l hl => by simpa [empty] using ok l hl

theorem listing {q c : ℕ} (A : Finset (Fin q)) (h : A.card = c) :
    ∃ g : Fin c → Fin q, Function.Injective g ∧ univ.image g = A := by
  let e : Fin c ≃ ↥A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans h)).symm
  refine ⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he),?_⟩
  ext x
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro hx
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end Ordering
namespace Refresh
open Contacts Paths Batch Ordering Donor
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def tracks (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (z : Fin 11) (f : Option (Fin q)) {L : Law} {a : Option (Fin 4)} {i : FirstState} {m : Fin 15}
    (x : Rank.Atoms (Paths.radix z.val) L a i m) : Prop :=
  let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
  let dirs := fun l (j : Fin 4) => (bundle45 k v).dir l (4*z.val+j.val)
  ∃ (g : Fin i.1.val → Fin q) (b : Fin (m.val-must a) → Fin q),
    (∃ h, g = (Ordering.listing (C 0) (c := i.1.val) h).choose) ∧
    (∃ h, b = (Ordering.listing (Ordering.additional (freshSet C) f) (c := m.val-must a) h).choose) ∧
    Function.Injective g ∧ univ.image g = C 0 ∧
    Function.Injective b ∧ univ.image b = Ordering.additional (freshSet C) f ∧
    (∀ j, (x.2.1 j).2 = dirs (g j)) ∧
    (∀ j, (x.2.2.1 j).1.val = turn C (b j) ∧ (x.2.2.1 j).2.2 = dirs (b j)) ∧
    ∀ l, f = some l → ∀ j, (x.2.2.2 j).2 = dirs l

theorem extra_dirs {n : ℕ} (d : Fin q → Rank.Draw n) (t : Fin q → Fin 4)
    (f : Option (Fin q)) (l : Fin q) (h : f = some l) :
    ∀ j, (Rank.extraDraw d t f j).2 = (d l).2 := by
  subst f
  intro j
  rfl

theorem encode_atom_mask (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (z : Fin 11) (L : Law) (i h : FirstState) (m : Fin 15)
    (f : Option (Fin q)) (fee : Miss → ℚ) :
    let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
    let a := f.map (turn C)
    i.1.val = (C 0).card → h.1.val = (C 4).card → m.val = (freshSet C).card →
    (∀ l, f = some l → l ∈ freshSet C) →
    (∀ l ∈ freshSet C, turn C l ∈ L.support) →
    ∃ e : Pool (Option (Fin q)) Ranks → Rank.Atoms (Paths.radix z.val) L a i m,
      (∀ u u', e u = e u' → ∀ l ∈ carrier C, u (some l) z = u' (some l) z) ∧
      (∀ u, tracks k r v z f (L := L) (a := a) (i := i) (m := m) (e u)) ∧
      ∀ u, (e u).1 = u none z ∧
        (Rank.evaluate (Rank.digitsAt z) (Rank.digitsAt z (e u).1) (Rank.dirs k z r)
          L.support a (e u).2).1 = tapeMask (bundle45 k v) (Event.path k r) u z ∧
        Rank.atom (Rank.digitsAt z) (Rank.dirs k z r) L a i h m fee (e u) =
        Rank.fixedCost L a i m * fee (tapeMask (bundle45 k v) (Event.path k r) u z) := by
  intro C a inc outc arr hf ok
  let g := (Ordering.listing (C 0) inc.symm).choose
  have ig : Function.Injective g := (Ordering.listing (C 0) inc.symm).choose_spec.1
  have eg : univ.image g = C 0 := (Ordering.listing (C 0) inc.symm).choose_spec.2
  have count : (Ordering.additional (freshSet C) f).card = m.val - must a := by
    rw [extra_count _ f hf (turn C),arr]
  let b := (Ordering.listing _ count).choose
  have ib : Function.Injective b := (Ordering.listing _ count).choose_spec.1
  have eb : univ.image b = Ordering.additional (freshSet C) f := (Ordering.listing _ count).choose_spec.2
  have fresh (j : Fin (m.val-must a)) : b j ∈ freshSet C := by
    have mem : b j ∈ Ordering.additional (freshSet C) f := by rw [← eb];exact mem_image_of_mem b (mem_univ j)
    rw [← (Ordering.groups C f hf).1]
    exact mem_union_left _ mem
  let times := fun j => (⟨turn C (b j),ok _ (fresh j)⟩ : ↥L.support)
  let E (u : Pool (Option (Fin q)) Ranks) : Rank.Atoms (Paths.radix z.val) L a i m :=
    let d := tapeDraw k z v u
    ⟨u none z,fun j => d (g j),fun j => (times j,d (b j)),Rank.extraDraw d (turn C) f⟩
  refine ⟨E,?_,?_,?_⟩
  · intro u u' eq l hl
    rw [carrier,← (Ordering.groups C f hf).1,← eg,← eb] at hl
    rcases mem_union.mp hl with h0 | h1
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h0
      exact congrArg (fun x => (x.2.1 j).1) eq
    rcases mem_union.mp h1 with ha | hc
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact congrArg (fun x => (x.2.2.1 j).2.1) eq
    have recover (f : Option (Fin q)) (mem : l ∈ Ordering.chosen f)
        (same : Rank.extraDraw (tapeDraw k z v u) (turn C) f =
          Rank.extraDraw (tapeDraw k z v u') (turn C) f) : u (some l) z = u' (some l) z := by
      cases f with
      | none => simp [Ordering.chosen] at mem
      | some x =>
        have hx : l = x := mem_singleton.mp mem
        subst l
        exact congrArg (fun d => (d ⟨0,Nat.zero_lt_one⟩).1) same
    exact recover f hc (congrArg (fun x => x.2.2.2) eq)
  · intro u
    exact ⟨g,b,⟨inc.symm,rfl⟩,⟨count,rfl⟩,ig,eg,ib,eb,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,
      fun l hl => extra_dirs (tapeDraw k z v u) (turn C) f l hl⟩
  intro u
  let y := (E u).2
  have eval : Rank.evaluate (Rank.digitsAt z) (Rank.digitsAt z (u none z)) (Rank.dirs k z r)
      L.support a y = (tapeMask (bundle45 k v) (Event.path k r) u z,(C 4).card) :=
    tape_eval k r v u z f hf g ig eg b ib eb L.support times (fun _ => rfl)
  refine ⟨rfl,congrArg Prod.fst eval,?_⟩
  change Rank.atom (Rank.digitsAt z) (Rank.dirs k z r) L a i h m fee (u none z,y) = _
  have feasible : L.feasible a i h m := Ordering.supported C L i h m inc outc arr f hf ok
  simp only [Rank.atom,eval,if_pos feasible,if_pos outc.symm]

theorem encode_atom (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (z : Fin 11) (L : Law) (i h : FirstState) (m : Fin 15)
    (f : Option (Fin q)) (fee : Miss → ℚ) :
    let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
    let a := f.map (turn C)
    i.1.val = (C 0).card → h.1.val = (C 4).card → m.val = (freshSet C).card →
    (∀ l, f = some l → l ∈ freshSet C) →
    (∀ l ∈ freshSet C, turn C l ∈ L.support) →
    ∃ e : Pool (Option (Fin q)) Ranks → Rank.Atoms (Paths.radix z.val) L a i m,
      (∀ u u', e u = e u' → ∀ l ∈ carrier C, u (some l) z = u' (some l) z) ∧
      (∀ u, tracks k r v z f (L := L) (a := a) (i := i) (m := m) (e u)) ∧
      ∀ u, (e u).1 = u none z ∧ Rank.atom (Rank.digitsAt z) (Rank.dirs k z r) L a i h m fee (e u) =
        Rank.fixedCost L a i m * fee (tapeMask (bundle45 k v) (Event.path k r) u z) := by
  intro C a inc outc arr hf ok
  obtain ⟨e,inj,ht,he⟩ := encode_atom_mask k r v z L i h m f fee inc outc arr hf ok
  exact ⟨e,inj,ht,fun u => ⟨(he u).1,(he u).2.2⟩⟩

theorem observed_atom (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) (z : Fin 11) (L : Law) (i h : FirstState) (m : Fin 15)
    (f : Option (Fin q)) (fee : Miss → ℚ) :
    let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
    let a := f.map (turn C)
    i.1.val = (C 0).card → h.1.val = (C 4).card → m.val = (freshSet C).card →
    (∀ l, f = some l → l ∈ freshSet C) →
    (∀ l ∈ freshSet C, turn C l ∈ L.support) →
    ∃ x : Rank.Atoms (Paths.radix z.val) L a i m,
      x.1 = u none z ∧ Rank.atom (Rank.digitsAt z) (Rank.dirs k z r) L a i h m fee x =
        Rank.fixedCost L a i m * fee (tapeMask (bundle45 k v) (Event.path k r) u z) := by
  intro C a inc outc arr hf ok
  obtain ⟨e,_,_,he⟩ := encode_atom k r v z L i h m f fee inc outc arr hf ok
  exact ⟨e u,he u⟩

end Refresh
#print axioms Refresh.encode_atom_mask
#print axioms Refresh.encode_atom
#print axioms Ordering.supported
#print axioms Ordering.listing
#print axioms Refresh.observed_atom
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
