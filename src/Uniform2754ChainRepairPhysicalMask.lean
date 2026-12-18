import Uniform2754ChainRepairPhysicalTransfer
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

def participants (Y : Fin n → Run) := univ.filter (fun i => Y i ≠ .dark)

theorem activeRun {r : Run} {y : Contacts.Path} (h : Models y w s r) :
    ¬Models y w s .dark ↔ r≠.dark := by
  refine not_congr ⟨fun e => ?_,fun e => e ▸ h⟩
  by_contra d
  obtain ⟨_,l,u⟩ := Run.span h.1 d
  have q := l.trans_le u
  exact Run.definite h.1 le_rfl l ((h.2 _ q).symm.trans (e.2 _ q))

theorem activeSet {Y : Fin n → Run} (h : ∀ i,Models (a i) w s (Y i)) :
    Wide.busy a w s = participants Y := by
  ext i
  simp only [Wide.busy,participants,mem_filter,activeRun (h i)]

theorem missingAt (a : Fin n → Contacts.Path) (w : Contacts.Path)
    (v : DrawRanks n) (s : ℕ) :
    Wide.Repair.missing a w (symbols v) s = missed a w v (Wide.busy a w s) s := by
  have iff (d : Fin 4) : covered w a (symbols v) (s+d.val) ↔
      heard a w v (Wide.busy a w s) (s+d.val) := by
    have all : covered w a (symbols v) (s+d.val) ↔
        ∃ i,sends (a i) w (s+d.val) (digit v.1 (s+d.val)) (digit (v.2 i) (s+d.val)) := by
      simp_rw [sends_eq]
      exact exists_or.symm
    rw [all]
    constructor
    · rintro ⟨i,e⟩
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
      intro hit
      have no : Reentry.event (a i) w (s+d.val)=.silent := hit.2 _ d.isLt
      rw [sends,no] at e
      exact (Nat.not_lt_zero _ e)
    rintro ⟨i,_,e⟩
    exact ⟨i,e⟩
  simp only [Wide.Repair.missing,missed,Wide.deficit,iff]

theorem shaped (yes : u.permitted bs g q f M T K (symbols v) B t) :
    ∀ d,let y := fun i => u.tracks i d
        u.masks d = (if d∈bs then holes d v (participants y) y else []) ∧
        y∈traces (participants y) ∧ (d∉bs → ∀ i,y i=.dark) := by
  obtain ⟨b,x,X,phys,_,_,e⟩ := yes
  have track (i d) : u.tracks i d = if d∈bs then X i d else .dark :=
    congrArg (fun r => r.tracks i d) e
  intro d y
  by_cases eq : d∈bs
  · have h (i) : Models ((play ∘ shifts b x) i) (goal B (Coins.shift b t)) d (y i) := by
      dsimp only [y]
      rw [track,if_pos eq]
      exact phys i d
    refine ⟨?_,Fintype.mem_piFinset.mpr ?_,fun n => False.elim (n eq)⟩
    · rw [if_pos eq,show u.masks d=_ from congrArg (fun r => r.masks d) e]
      simp only [truncate,if_pos eq,missingAt,activeSet h]
      exact holes_eq (fun i _ => h i)
    intro i
    by_cases z : y i=.dark
    · simp [participants,z]
    simp only [participants,mem_filter,mem_univ,true_and,if_pos z]
    exact listed4 (h i).1 z
  have none (i) : y i=.dark := by dsimp only [y];rw [track,if_neg eq]
  refine ⟨?_,Fintype.mem_piFinset.mpr ?_,fun _ => none⟩
  · rw [if_neg eq,show u.masks d=_ from congrArg (fun r => r.masks d) e]
    simp [truncate,eq]
  intro i
  simp [participants,none]

#print axioms shaped
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

