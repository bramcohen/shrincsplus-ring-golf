import Uniform2754TransportBottomDriverProjection
namespace Uniform2754.Compiler.Channel
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection
    (Dig DigTab Starts frame opening askHash askSign askHash_ok askSign_ok chosen)
open _root_.Alias29.TableRun
open _root_.Alias29.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option exponentiation.threshold 10000
variable (d : Dig) (r : Starts) (T : DigTab) (b : CoreState) (x : Salt) (m : Message)

def digestAt :=
  if (b.mst m).hon = some x then (b.mst m).dig else (b.cache (x,m)).getD none

def signedAt :=
  if ∃ y, IsSignedAt b m y then (b.mst m).hon.bind fun y => (b.mst m).dig.map fun z => (y,z)
  else none

theorem digestAt_eq (ok : TInv d r T b) (sealed : ¬Rel b (x,m)) :
    digestAt b x m = T (x,m) := by
  unfold digestAt
  split
  · rename_i hon
    have present : ∃ g, (b.mst m).dig = some g := by
      have ne : b.mst m ≠ .hidden x := fun he => sealed (.inl he)
      cases e : b.mst m <;> simp [e,MState.hon,MState.dig] at hon ne ⊢
      all_goals simp_all
    obtain ⟨g,he⟩ := present
    exact he.trans (ok.dig m x g hon he).symm
  rename_i h
  cases e : b.cache (x,m) with
  | none => exact (sealed (.inr ⟨e,h⟩)).elim
  | some z => exact ok.cache _ z e

theorem signedAt_eq (ok : TInv d r T b)
    (read : ∀ y g, opening d r T m = some (y,g) → IsSignedAt b m y) :
    signedAt b m = opening d r T m := by
  unfold signedAt
  split
  · rename_i e
    obtain ⟨y,g,hy⟩ := e
    have touched : b.mst m ≠ .untouched := by
      rcases hy with he|⟨k,he⟩ <;> rw [he] <;> simp
    have hon : (b.mst m).hon = some y := by
      rcases hy with he|⟨k,he⟩ <;> rw [he] <;> rfl
    have dig : (b.mst m).dig = some g := by
      rcases hy with he|⟨k,he⟩ <;> rw [he] <;> rfl
    rw [opening,chosen,←ok.hon m touched,hon,dig]
    simp [ok.dig m y g hon dig]
  rename_i neg
  cases e : opening d r T m with
  | none => rfl
  | some o => exact (neg ⟨o.1,read o.1 o.2 e⟩).elim

theorem fresh_not_relevant (h : ¬IsHon b (x,m)) :
    ¬Rel (ehqFresh T x m b).2 (x,m) := by
  have ne : b.mst m ≠ .hidden x := fun e => h (by unfold IsHon; simp [e,MState.hon])
  unfold ehqFresh
  cases hc : b.cache (x,m) with
  | some v => simp [_root_.Alias29.TableRun.Rel,ne,hc]
  | none => cases T (x,m) <;> simp [_root_.Alias29.TableRun.Rel,ne]

theorem done_read (ok : TInv d r T b) :
    ¬Rel (askHash d r T x m b) (x,m) := by
  obtain ⟨i,t,_⟩ := etouch_props d m r T b ok
  unfold askHash
  generalize etouch d m r T b = c at i t ⊢
  unfold ehqLookup
  cases he : c.mst m with
  | untouched => contradiction
  | noHon => exact fresh_not_relevant T c x m (by simp [IsHon,he,MState.hon])
  | hidden y =>
    by_cases eq : x = y
    · subst y
      have selected := (i.hon m t).symm.trans (show (c.mst m).hon = some x by rw [he];rfl)
      obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp
        (ewalk_some_acc d m (r m) T _ _ _ _ selected)
      simp [hg,_root_.Alias29.TableRun.Rel,earlyUpd,IsHon,MState.hon]
    · simp only [if_neg eq]
      exact fresh_not_relevant T c x m (by simp [IsHon,he,MState.hon,Ne.symm eq])
  | earlyHit y g k | signedFresh y g | signedEarly y g k =>
    by_cases eq : x = y
    · subst y; simp [_root_.Alias29.TableRun.Rel,IsHon,he,MState.hon]
    · simp only [if_neg eq]
      exact fresh_not_relevant T c x m (by simp [IsHon,he,MState.hon,Ne.symm eq])

#print axioms done_read
end
end Uniform2754.Compiler.Channel

