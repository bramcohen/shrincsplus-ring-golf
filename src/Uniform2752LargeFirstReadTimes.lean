import Uniform2752LargeFirstReadSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Ordering
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

def entering (z : Fin 11) (i : Fin (t.state z.castSucc).1.val) :=
  p.entryLabel k t r S c labels x y fallback ⟨z,i⟩

structure Active : Prop where
  start : actualSet k r v 0 = S
  counts : tapeCounts (bundle45 k v) (Event.path k r) t
  fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
              (∀ l, labels z = some l → l ∈ freshSet C) ∧
                (labels z).map (turn C) = compulsory c z
  names : ∀ z, y z ∈ p.blockNames k t r v c labels x z

variable (ok : p.Active k t r S c labels x y v) (z : Fin 11)

include ok in
theorem entering_lineup :
    Function.Injective (p.entering k t r S c labels x y fallback z) ∧
    univ.image (p.entering k t r S c labels x y fallback z) =
      Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 ∧
    Function.Injective (y z) ∧
    Rank.Lineup (f := compulsory c z) (paths45 k v) (Event.path k r) (4*z.val) (x z).2
      (p.entering k t r S c labels x y fallback z) (y z) (labels z) := by
  let C := p.roster k t r S c labels x y z.val
  have eq : Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 = C :=
    (p.roster_eq k t r S c labels x y v ok.start ok.counts ok.fits ok.names z.val z.isLt.le).symm
  have size : C.card = (t.state z.castSucc).1.val :=
    (congrArg Finset.card eq.symm).trans (ok.counts z).1.symm
  have g : p.entering k t r S c labels x y fallback z = (Ordering.listing C size).choose := by
    funext i
    exact dif_pos size
  rw [g,eq]
  exact ⟨(Ordering.listing C size).choose_spec.1,(Ordering.listing C size).choose_spec.2,
    p.named_lineup k t r v c labels x z C size eq (ok.fits z).1 (ok.fits z).2 (y z) (ok.names z)⟩
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

def entryDir (i : Entries t) :=
  Rank.runDir (Event.path k r) (4*i.1.val)
    (Rank.entryEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2)

def extraDir (i : Extras t c) :=
  Rank.incomingDir (Event.path k r) (4*i.1.val) (p.extraTurn k t c x i)
    (Rank.extraEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2)

def fixedDir (i : Fixed c) :=
  Rank.incomingDir (Event.path k r) (4*i.1.val) ((compulsory c i.1).getD 0).val
    (Rank.fixedEnd (f := compulsory c i.1) (Event.path k r) (4*i.1.val) (x i.1).2 i.2)

variable (ok : p.Active k t r S c labels x y v)
include ok

theorem entry_witness (i : Entries t) :
    (p.entryPoint k t r c x i).witness
      (paths45 k v (p.entryLabel k t r S c labels x y fallback i))
      (p.entryDir k t r c x i) :=
  ((p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.entries i.2).witness

theorem extra_witness (i : Extras t c) :
    (p.extraPoint k t r c x i).witness (paths45 k v (extraLabel t c y i))
      (p.extraDir k t r c x i) :=
  ((p.entering_lineup k t r S c labels x y (extraLabel t c y i) v ok i.1).2.2.2.extras i.2).witness false

theorem fixed_witness (i : Fixed c) (l : Fin q) (hl : labels i.1 = some l) :
    (p.fixedPoint k t r c x i).witness (paths45 k v l) (p.fixedDir k t r c x i) := by
  obtain ⟨j,h⟩ := (p.entering_lineup k t r S c labels x y l v ok i.1).2.2.2.fixed l hl
  have eq : j = i.2 := by
    have le : must (compulsory c i.1) ≤ 1 := by unfold must; split <;> omega
    exact Fin.ext (by omega)
  subst j
  exact h.witness true

theorem entry_extra_ne (z : Fin 11) (i : Fin (t.state z.castSucc).1.val)
    (j : Fin ((t.arrivals z).val - must (compulsory c z))) :
    p.entering k t r S c labels x y fallback z i ≠ y z j := by
  have h := (p.entering_lineup k t r S c labels x y fallback v ok z).2.2.2
  intro e
  have atStart := (h.entries i).start
  rw [e] at atStart
  exact (h.extras j).not_before (Nat.zero_le _) atStart
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

def fixedLabel (i : Fixed c) := (labels i.1).getD fallback

theorem fixed_time (i : Fixed c) :
    4*i.1.val ≤ (p.fixedPoint k t r c x i).start ∧
      (p.fixedPoint k t r c x i).start < 4*(i.1.val+1) := by
  simp only [fixedPoint,Rank.incomingInterval]
  have := ((compulsory c i.1).getD 0).isLt
  omega

variable (ok : p.Active k t r S c labels x y v)
include ok

theorem fixed_eq (i : Fixed c) :
    labels i.1 = some (fixedLabel c labels fallback i) := by
  have fit := (ok.fits i.1).2
  unfold fixedLabel
  cases h : labels i.1 with
  | some l => rfl
  | none =>
    rw [h,Option.map_none] at fit
    have small := i.2.isLt
    have bound : must (compulsory c i.1) = 0 := by rw [← fit]; rfl
    omega

theorem entry_causal (i : Entries t)
    (labels' : Fin 11 → Option (Fin q)) (y' : (z : Fin 11) → Naming q t c z)
    (v' : Fin q → Donor.Tape45 (Event.width k)) (ok' : p.Active k t r S c labels' x y' v')
    (extra : ∀ a : Extras t c,
      (p.extraPoint k t r c x a).start < (p.entryPoint k t r c x i).start →
      extraLabel t c y a = extraLabel t c y' a)
    (forced : ∀ a : Fixed c,
      (p.fixedPoint k t r c x a).start < (p.entryPoint k t r c x i).start →
      fixedLabel c labels fallback a = fixedLabel c labels' fallback a) :
    p.entryLabel k t r S c labels x y fallback i =
      p.entryLabel k t r S c labels' x y' fallback i := by
  apply p.entry_prefix k t r S c labels x y labels' y' fallback i
  intro z hz
  have start : (p.entryPoint k t r c x i).start = 4*i.1.val := rfl
  constructor
  · by_cases h : compulsory c z = none
    · have no : ∀ a : Option (Fin q), ∀ f : Fin q → Fin 4, a.map f = compulsory c z →
          a = none := by
        intro a f ha
        rw [h] at ha
        cases a with
        | none => rfl
        | some _ => contradiction
      exact (no _ _ (ok.fits z).2).trans (no _ _ (ok'.fits z).2).symm
    have one : must (compulsory c z) = 1 := by
      cases e : compulsory c z with
      | none => exact (h e).elim
      | some _ => rfl
    let a : Fixed c := ⟨z,⟨0,by omega⟩⟩
    have time := (p.fixed_time k t r c x a).2
    have first := forced a (by rw [start]; change _ < 4*(z.val+1) at time; omega)
    exact (p.fixed_eq k t r S c labels x y fallback v ok a).trans
      ((congrArg some first).trans (p.fixed_eq k t r S c labels' x y' fallback v' ok' a).symm)
  funext j
  have time := (p.extra_time k t r c x ⟨z,j⟩).2
  exact extra ⟨z,j⟩ (by rw [start]; change _ < 4*(z.val+1) at time; omega)
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

abbrev Runs (t : Timeline) (c : Change) := Entries t ⊕ Extras t c ⊕ Fixed c

def runLabel : Runs t c → Fin q :=
  Sum.elim (p.entryLabel k t r S c labels x y fallback)
    (Sum.elim (extraLabel t c y) (fixedLabel c labels fallback))

def runPoint : Runs t c → Interval :=
  Sum.elim (p.entryPoint k t r c x)
    (Sum.elim (p.extraPoint k t r c x) (p.fixedPoint k t r c x))

def runDirection : Runs t c → ℕ → Bool :=
  Sum.elim (p.entryDir k t r c x)
    (Sum.elim (p.extraDir k t r c x) (p.fixedDir k t r c x))

def runBlock : Runs t c → Fin 11 :=
  Sum.elim Sigma.fst (Sum.elim Sigma.fst Sigma.fst)

variable (ok : p.Active k t r S c labels x y v)
include ok

theorem run_witness (i : Runs t c) :
    (p.runPoint k t r c x i).witness
      (paths45 k v (p.runLabel k t r S c labels x y fallback i))
      (p.runDirection k t r c x i) := by
  rcases i with i | i | i
  · exact p.entry_witness k t r S c labels x y fallback v ok i
  · exact p.extra_witness k t r S c labels x y v ok i
  exact p.fixed_witness k t r S c labels x y v ok i _
    (p.fixed_eq k t r S c labels x y fallback v ok i)

theorem survives (z : Fin 11) (l : Fin q)
    (h : l ∈ actualSet k r v (z.val+1)) :
    ∃ i : Runs t c, runBlock t c i = z ∧
      p.runLabel k t r S c labels x y fallback i = l ∧
      (p.runPoint k t r c x i).finish = 4*(z.val+1) ∧
      (p.runPoint k t r c x i).dst = ((Event.path k r).site (4*(z.val+1))).val := by
  have hit : l ∈ Rank.centers (paths45 k v) (Event.path k r) (4*z.val) 4 := by
    unfold actualSet at h
    rw [Nat.mul_succ] at h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have lineup := (p.entering_lineup k t r S c labels x y fallback v ok z).2.2.2
  rw [lineup.finish] at hit
  rcases (mem_filter.mp hit).2 with ⟨i,hi,done⟩ | ⟨i,hi,done⟩ | ⟨hl,i,done⟩
  · refine ⟨.inl ⟨z,i⟩,rfl,hi,?_⟩
    simp only [runPoint,Sum.elim_inl,entryPoint,Rank.entryInterval,done,
      Rank.releaseSite,Nat.mul_succ]
    constructor <;> rfl
  · refine ⟨.inr (.inl ⟨z,i⟩),rfl,hi,?_⟩
    simp only [runPoint,Sum.elim_inr,Sum.elim_inl,extraPoint,Rank.incomingInterval,
      done,Rank.releaseSite,Nat.mul_succ]
    constructor <;> rfl
  refine ⟨.inr (.inr ⟨z,i⟩),rfl,?_,?_⟩
  · change (labels z).getD fallback = l
    rw [hl]; rfl
  simp only [runPoint,Sum.elim_inr,fixedPoint,Rank.incomingInterval,
    done,Rank.releaseSite,Nat.mul_succ]
  constructor <;> rfl
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

theorem run_times (i : Runs t c) :
    4*(runBlock t c i).val ≤ (p.runPoint k t r c x i).start ∧
      (p.runPoint k t r c x i).start < (p.runPoint k t r c x i).finish ∧
      (p.runPoint k t r c x i).finish ≤ 4*((runBlock t c i).val+1) := by
  rcases i with i|i|i
  · simp only [runBlock,runPoint,Sum.elim_inl,entryPoint,Rank.entryInterval]
    omega
  · have lo := (Rank.readEnd_cut (Rank.window (Event.path k r) (4*i.1.val))
      ((x i.1).2.2.1 i.2).1.val.succ ((x i.1).2.2.1 i.2).2.2).1
    simp only [runBlock,runPoint,Sum.elim_inl,Sum.elim_inr,extraPoint,
      Rank.incomingInterval,extraTurn,Rank.extraEnd]
    simp only [Fin.val_succ] at lo
    have := ((x i.1).2.2.1 i.2).1.val.isLt
    omega
  have lo := (Rank.readEnd_cut (Rank.window (Event.path k r) (4*i.1.val))
    ((compulsory c i.1).getD 0).succ ((x i.1).2.2.2 i.2).2).1
  simp only [runBlock,runPoint,Sum.elim_inr,fixedPoint,Rank.incomingInterval,Rank.fixedEnd]
  simp only [Fin.val_succ] at lo
  have := ((compulsory c i.1).getD 0).isLt
  omega

theorem run_stop (i : Runs t c) : (p.runPoint k t r c x i).finish ≤ 44 := by
  have bound := (p.run_times k t r c x i).2.2
  have := (runBlock t c i).isLt
  omega

theorem run_before (i j : Runs t c) (lt : runBlock t c i < runBlock t c j) :
    (p.runPoint k t r c x i).finish ≤ (p.runPoint k t r c x j).start := by
  have endAt := (p.run_times k t r c x i).2.2
  have start := (p.run_times k t r c x j).1
  omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
