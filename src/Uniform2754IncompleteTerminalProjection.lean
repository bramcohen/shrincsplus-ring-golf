import Uniform2754IncompleteTerminalLate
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open _root_.Uniform2754.IncompleteLaw (spec32)

def realizes (k : Fin 3) (B : ℕ) (s : Finset (Fin n)) (e : Shape n)
    (m l : MaskRow s) (z : EndRow s) :=
  ∃ (r : Ticket) (b : Bucket n), needed B k r b s ∧ e.1 = readBits r B (46-B) ∧
    (∀ i : s, contact k B r (b i.val) (e.2 i.val)) ∧
    (∀ i ∉ s, e.2 i = ⟨0,0,[]⟩) ∧
    (B = 36 → ∀ i : s, (m i).val = physicalMask 9 r (b i.val)) ∧
    (∀ i : s, (l i).val = physicalMask 10 r (b i.val)) ∧
    z none = GuardTile.digit r.2 ∧ ∀ i : s, z (some i) = GuardTile.digit (b i.val).2

theorem realizesOfSelected {d : DrawRanks n} {e : Shape n}
    (branch : B = 36 ∨ B = 40) (sel : selected k B s d e) :
    realizes k B s e (compare9 s d) (compare10 s d) (guardColumn s d) := by
  obtain ⟨r,b,p,hr,pos,h,off⟩ := sel
  rw [criterion,if_pos branch] at p
  have keep : retained B r b s d := ⟨hr,fun i => (h i i.property).1⟩
  exact ⟨r,b,p,pos,fun i => (h i i.property).2.1,off,fun he => keep.nine he.le,
    keep.ten (by omega),keep.last⟩

theorem projectBound (ok : Matches spec32 lastCode) (branch : B = 36 ∨ B = 40)
    (s : Finset (Fin n)) (e : Shape n) :
    probability (fun d => selected k B s d e) ≤
      maskMean (fun m => maskMean (fun l => avg (fun z => Masks.ind (realizes k B s e m l z)))) := by
  rw [←pairLaw ok s (fun m l z => Masks.ind (realizes k B s e m l z))]
  exact probMono (Q:=fun d => realizes k B s e (compare9 s d) (compare10 s d) (guardColumn s d))
    (fun _ => realizesOfSelected branch)

#print axioms projectBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
