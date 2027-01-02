import Uniform2752LargeFirstTapeRecords
import Uniform2752LargeFirstRouteHorizon
import Uniform2752LargeFirstTapeEval
import Uniform2752LargeFirstAtoms
import Uniform2752LargeFirstShiftCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Ordering MiddleBand Donor
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def rankVolume (t : Timeline) : ℕ :=
  ∏ z : Fin 11, Paths.radix z.val ^
    ((t.state z.castSucc).1.val + (t.arrivals z).val + 1)

theorem tape_rank_sum (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (b : Pool (Option (Fin q)) Ranks) (t : Timeline)
    (ht : tapeCounts (bundle45 k v) (Event.path k r) t)
    (F : Vector11 → (Fin 11 → Miss) → ℚ) :
    let S := participants k (tapeBucket k r v b) r
    let M := tapeMask (bundle45 k v) (Event.path k r)
    (∑ u, F (u none) (M u)) * (rankVolume t : ℚ) =
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ w : Slice (Group S) Ranks, F (fun z => w z none) (M (insertAt (label S) b w)) := by
  intro S M
  let a := tapeBucket k r v b
  have hp (l : Fin q) (i : ℕ) (hi : i ≤ 44) :
      (bundle45 k v).pos l i = (Event.path k (a l)).site i :=
    tape_ticket_site k r (v l) (b (some l)) i (by omega)
  have cnt := (counts_before k a r t hp).mp ht
  have vol : rankVolume t = ∏ z : Fin 11, Paths.radix z.val ^
      (incoming (MiddleBand.physical k q) a r z + arrivals11 (MiddleBand.physical k q) a r z + 1) := by
    refine prod_congr rfl fun z _ => ?_
    rw [incoming_eq,arrivals11_eq,(cnt z).1,(cnt z).2.2]
    rfl
  have mask (u : Pool (Option (Fin q)) Ranks) :
      M u = projected k a r (select (label S) u) :=
    mask_before k a r u hp (fun l i hi => tape_ticket_dir k r (v l) (b (some l)) i (by omega))
  have liftMask (w : Slice (Group S) Ranks) :
      M (insertAt (label S) b w) = projected k a r w := by
    rw [mask,read_insert _ (distinct S)]
  simp only [vol,liftMask]
  conv_lhs => arg 1; arg 2; ext u; rw [mask]
  exact rank_average k a r (fun w => F (fun z => w z none) (projected k a r w))

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Donor Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem tape_carrier (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (b : Pool (Option (Fin q)) Ranks) (z : Fin 11) :
    participants k (tapeBucket k r v b) r z =
      carrier (sameSite (bundle45 k v) (Event.path k r) z) := by
  let a := tapeBucket k r v b
  have same (i : ℕ) (hi : i ≤ 4) :
      active k a r z i = sameSite (bundle45 k v) (Event.path k r) z i := by
    ext l
    have mem : l ∈ active k a r z i ↔
        (Event.path k (a l)).site (4*z.val+i) = (Event.path k r).site (4*z.val+i) :=
      mem_filter.trans (and_iff_right (mem_univ _))
    have hp : (bundle45 k v).pos l (4*z.val+i) = (Event.path k (a l)).site (4*z.val+i) :=
      tape_ticket_site k r (v l) (b (some l)) _ (by omega)
    rw [mem,sameSite,mem_filter,and_iff_right (mem_univ _),hp]
  have fresh : freshSet (active k a r z) = freshSet (sameSite (bundle45 k v) (Event.path k r) z) := by
    unfold freshSet
    refine biUnion_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [same (i+1) (by omega),same i (by omega)]
  change carrier (active k a r z) = _
  rw [carrier,carrier,same 0 (by decide),fresh]

theorem slice_injective {H : Type} (S : Fin 11 → Finset (Fin q))
    (b : Pool (Option (Fin q)) Ranks) (E : Pool (Option (Fin q)) Ranks → H)
    (eq : ∀ u v, E u = E v → ∀ z, u none z = v none z ∧
      ∀ l ∈ S z, u (some l) z = v (some l) z) :
    Function.Injective (fun w => E (insertAt (label S) b w)) := by
  intro w w' h
  have same := eq _ _ h
  have e : select (label S) (insertAt (label S) b w) =
      select (label S) (insertAt (label S) b w') := by
    funext z i
    cases i with
    | none => exact (same z).1
    | some l => exact (same z).2 l.val l.property
  rwa [read_insert _ (distinct S),read_insert _ (distinct S)] at e

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def observedAt (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (w : Path) (c : Change)
    (z : Fin 11) (u : Ranks z) (M : Miss) (f : Option (Fin 4)) : Prop :=
  let s := (p.rates k).slots p.initial j z
  let i := t.state z.castSucc
  let h := t.state z.succ
  let fee := s.toll j z i h (erased c z)
  ∃ x : Rank.Atoms (Paths.radix z.val) s.law f i (t.arrivals z),
    x.1 = u ∧ Rank.atom (Rank.digitsAt z) (targetDirs w z) s.law f i h (t.arrivals z) fee x =
      Rank.fixedCost s.law f i (t.arrivals z) * fee M

def observedCost (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (c : Change)
    (z : Fin 11) (M : Miss) :=
  let s := (p.rates k).slots p.initial j z
  Rank.fixedCost s.law (compulsory c z) (t.state z.castSucc) (t.arrivals z) *
    s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z) M

theorem observed_history (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (u : Pool (Option (Fin q)) Ranks)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    ∃ x : p.History k t c, ∀ z, (x z).1 = u none z ∧
      p.blockCost k j t (targetDirs (Event.path k r)) c z (x z) =
        p.observedCost k j t c z (tapeMask (bundle45 k v) (Event.path k r) u z) := by
  have block (z : Fin 11) : p.observedAt k j t (Event.path k r) c z (u none z)
      (tapeMask (bundle45 k v) (Event.path k r) u z) (compulsory c z) := by
    obtain ⟨hf,eq,ok⟩ := fits z
    obtain ⟨a,b,d⟩ := counts z
    rw [← eq]
    let s := (p.rates k).slots p.initial j z
    exact observed_atom k r v u z s.law (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
      (labels z) (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z)) a b d hf ok
  exact ⟨fun z => (block z).choose,fun z => (block z).choose_spec⟩

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

/-- Evaluated misses before removing any free turn from the toll. -/
def historyMask (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path) (c : Change)
    (x : p.History k t c) (z : Fin 11) : Miss :=
  (Rank.evaluate (Rank.digitsAt z) (Rank.digitsAt z (x z).1) (targetDirs w z)
    ((p.rates k).law z).support (compulsory c z) (x z).2).1

def encodedAt (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (w : Path) (c : Change)
    (z : Fin 11) (C : ℕ → Finset (Fin q)) (r : Ticket) (v : Fin q → Tape45 (Event.width k)) (fLabel : Option (Fin q)) (M : Pool (Option (Fin q)) Ranks → Miss) (f : Option (Fin 4)) : Prop :=
  let s := (p.rates k).slots p.initial j z
  let i := t.state z.castSucc
  let h := t.state z.succ
  let fee := s.toll j z i h (erased c z)
  ∃ e : Pool (Option (Fin q)) Ranks → Rank.Atoms (Paths.radix z.val) s.law f i (t.arrivals z),
    (∀ u u', e u = e u' → ∀ l ∈ carrier C, u (some l) z = u' (some l) z) ∧
    (∀ u, tracks k r v z fLabel (L := s.law) (a := f) (i := i) (m := t.arrivals z) (e u)) ∧
    ∀ u, (e u).1 = u none z ∧
      (Rank.evaluate (Rank.digitsAt z) (Rank.digitsAt z (e u).1) (targetDirs w z)
        s.law.support f (e u).2).1 = M u ∧
      Rank.atom (Rank.digitsAt z) (targetDirs w z) s.law f i h (t.arrivals z) fee (e u) =
      Rank.fixedCost s.law f i (t.arrivals z) * fee (M u)

theorem encode_history_mask (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (b : Pool (Option (Fin q)) Ranks)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    let S := Refresh.participants k (tapeBucket k r v b) r
    ∃ E : Slice (Group S) Ranks → p.History k t c, Function.Injective E ∧
      ∀ w z, tracks k r v z (labels z) (L := (p.rates k).law z)
        (a := compulsory c z) (i := t.state z.castSucc) (m := t.arrivals z) (E w z) ∧ (E w z).1 = w z none ∧
        p.historyMask k t (Event.path k r) c (E w) z =
          tapeMask (bundle45 k v) (Event.path k r) (insertAt (label S) b w) z ∧
        p.blockCost k j t (targetDirs (Event.path k r)) c z (E w z) =
          p.observedCost k j t c z
            (tapeMask (bundle45 k v) (Event.path k r) (insertAt (label S) b w) z) := by
  intro S
  have block (z : Fin 11) : p.encodedAt k j t (Event.path k r) c z
      (Refresh.sameSite (bundle45 k v) (Event.path k r) z)
      r v (labels z) (fun u => tapeMask (bundle45 k v) (Event.path k r) u z) (compulsory c z) := by
    obtain ⟨hf,eq,ok⟩ := fits z
    obtain ⟨a,b,d⟩ := counts z
    rw [← eq]
    let s := (p.rates k).slots p.initial j z
    exact encode_atom_mask k r v z s.law (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
      (labels z) (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z)) a b d hf ok
  let E (u : Pool (Option (Fin q)) Ranks) : p.History k t c := fun z => (block z).choose u
  refine ⟨fun w => E (insertAt (label S) b w),slice_injective S b E ?_,?_⟩
  · intro u u' eq z
    have same : (block z).choose u = (block z).choose u' := congrFun eq z
    have he := (block z).choose_spec
    constructor
    · exact (he.2.2 u).1.symm.trans ((congrArg Prod.fst same).trans (he.2.2 u').1)
    · unfold S
      rw [tape_carrier]
      exact he.1 u u' same
  · intro w z
    obtain ⟨first,mask,cost⟩ := (block z).choose_spec.2.2 (insertAt (label S) b w)
    have read := congrFun (congrFun (read_insert (label S) (Refresh.distinct S) b w) z) none
    exact ⟨(block z).choose_spec.2.1 _,first.trans read,mask,cost⟩

theorem encode_history (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (b : Pool (Option (Fin q)) Ranks)
    (c : Change) (labels : Fin 11 → Option (Fin q))
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z;
      (∀ l, labels z = some l → l ∈ freshSet C) ∧
      (labels z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support) :
    let S := Refresh.participants k (tapeBucket k r v b) r
    ∃ E : Slice (Group S) Ranks → p.History k t c, Function.Injective E ∧
      ∀ w z, tracks k r v z (labels z) (L := (p.rates k).law z)
        (a := compulsory c z) (i := t.state z.castSucc) (m := t.arrivals z) (E w z) ∧ (E w z).1 = w z none ∧
        p.blockCost k j t (targetDirs (Event.path k r)) c z (E w z) =
          p.observedCost k j t c z
            (tapeMask (bundle45 k v) (Event.path k r) (insertAt (label S) b w) z) := by
  intro S
  obtain ⟨E,inj,he⟩ := p.encode_history_mask k j t r v b c labels counts fits
  exact ⟨E,inj,fun w z => ⟨(he w z).1,(he w z).2.1,(he w z).2.2.2⟩⟩

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
