import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ}
    {x y z : H} {s : Fin 3}

theorem calendarComplete
    (a : f.marker p t (far s) 0 x) (b : f.marker p t 1 1 y)
    (c : f.marker p t (near s) (size (near s)) z) :
    Complete f p t 11 [⟨far s,0,x⟩,⟨1,1,y⟩,⟨near s,size (near s),z⟩] := by
  fin_cases s <;>
    exact .take ⟨⟨by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],a⟩,by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]⟩ (by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size])
      (.take ⟨⟨by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],b⟩,by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]⟩ (by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size])
      (.take ⟨⟨by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],c⟩,by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]⟩ (by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]) .done))

theorem calendarBlocked
    (a : f.marker p t (far s) 0 x) (b : f.marker p t 1 1 y)
    (c : f.marker p t (near s) (size (near s)) z)
    (u : ℤ) (lo : 0 ≤ u) (hi : u < size 11) :
    f.blocked p t 11 u := by
  change u < 2048 at hi
  by_cases l : u < 512
  · refine ⟨far s,by fin_cases s <;> decide,0,x,a,?_⟩
    fin_cases s <;> simp [FrameOf.covers,far,size] <;> omega
  by_cases m : u < 1536
  · exact ⟨1,by decide,1,y,b,by simp [FrameOf.covers,size];omega⟩
  refine ⟨near s,by fin_cases s <;> decide,_,z,c,?_⟩
  fin_cases s <;> simp [FrameOf.covers,near,size] <;> omega

private theorem grandPair (d e : Bool) {h : H}
    (a : f.marker p t 1 ((d.toNat:ℤ)+e.toNat) h) :
    Pair (p.pos h (t+1)) (step (step f.site (f.turnBit d)) (f.turnBit e)) := by
  have af := f.stepSite a.2.2 (!e)
  have bf := f.stepSite (f.stepSite f.zeroSite d) e
  have eq : step (step f.site (f.turnBit d)) (f.turnBit e) =
      step (p.pos h (t+1)) (f.turnBit (!e)) := by
    refine FrameOf.siteUnique bf (Eq.trans af ?_)
    change Geometry.same (2 * (1024 + ((d.toNat:ℤ)+e.toNat)) + (!e).toNat)
      (2 * (2*0+(d.toNat:ℤ)) + e.toNat)
    cases d <;> cases e <;> rfl
  cases u : f.turnBit (!e) <;> rw [u] at eq
  · exact Or.inl eq
  exact Or.inr eq

private theorem invTurn (f : FrameOf) (b : Bool) : f.turnBit (f.turnBit b) = b := by
  cases u : f.reverse <;> simp [FrameOf.turnBit,u]

theorem calendarJoined
    (a : f.marker p t (far s) 0 x) (b : f.marker p t 1 1 y)
    (c : f.marker p t (near s) (size (near s)) z) (m : ℕ) :
    Contacts.Joined p (m+2) t f.site := by
  rw [Contacts.Joined]
  intro d
  obtain ⟨d,rfl⟩ : ∃ e, d = f.turnBit e := ⟨_,(invTurn f d).symm⟩
  cases d with
  | false =>
    by_cases e : far s = 0
    · rw [e] at a
      exact joinedPair p _ (FrameOf.rootPair (c:=false) a)
    left
    rw [Contacts.Joined]
    intro v
    obtain ⟨v,rfl⟩ : ∃ e, v = f.turnBit e := ⟨_,(invTurn f v).symm⟩
    cases v
    · rw [show far s = 1 by unfold far at *; split at e <;> simp_all] at a
      exact joinedPair p _ (grandPair false false a)
    exact joinedPair p _ (grandPair false true b)
  | true =>
    by_cases e : near s = 0
    · rw [e] at c
      exact joinedPair p _ (FrameOf.rootPair (c:=true) c)
    left
    rw [Contacts.Joined]
    intro v
    obtain ⟨v,rfl⟩ : ∃ e, v = f.turnBit e := ⟨_,(invTurn f v).symm⟩
    cases v
    · exact joinedPair p _ (grandPair true false b)
    rw [show near s = 1 by unfold near at *; split at e <;> simp_all] at c
    exact joinedPair p _ (grandPair true true c)

variable {j n : ℕ} {k : Fin 3} {r : Ticket} {u : Bucket n}
theorem pins_shape {v : Names n} (e : pins j k u r v) : shape j 3 k n u r :=
  ⟨e.1,_,calendarComplete (s:=v.1) e.2.1 e.2.2.1 e.2.2.2,rfl⟩

theorem shape_iff_pins : shape j 3 k n u r ↔ ∃ v, pins j k u r v :=
  ⟨named, fun ⟨_,e⟩ => pins_shape e⟩

#print axioms calendarJoined
#print axioms shape_iff_pins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
