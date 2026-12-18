import Uniform2754TransportBottomDriverReadout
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

structure Later (b c : CoreState) : Prop where
  valid : TInv d r T c
  grows : Grow b c
  shrinks : Mono b c

variable {d r T b}
theorem Later.start (ok : TInv d r T b) : Later d r T b b :=
  ⟨ok,Grow.refl _,Mono.refl _⟩

theorem Later.append {c f : CoreState} (h : Later d r T b c) (t : Later d r T c f) :
    Later d r T b f :=
  ⟨t.valid,h.grows.trans t.grows,h.shrinks.trans t.shrinks⟩

theorem hash_later (ok : TInv d r T b) :
    Later d r T b (askHash d r T x m b) := by
  obtain ⟨i,t,g,_⟩ := etouch_props d m r T b ok
  obtain ⟨_,j,l,_⟩ := ehqLookup_props i x m t
  exact ⟨j,g.trans l,(etouch_mono d m r T b).trans (ehqLookup_mono _ _ _ _)⟩

theorem sign_later (ok : TInv d r T b) :
    Later d r T b (askSign d r T m b) := by
  obtain ⟨i,t,g,_⟩ := etouch_props d m r T b ok
  obtain ⟨_,j,l,_⟩ := esignLookup_props i m t
  exact ⟨j,g.trans l,(etouch_mono d m r T b).trans (esignLookup_mono _ _ _)⟩

theorem digest_reply {f : CoreState} (ok : TInv d r T b)
    (next : Later d r T (askHash d r T x m b) f) : digestAt f x m = T (x,m) :=
  digestAt_eq d r T f x m next.valid
    (fun rel => done_read d r T b x m ok (next.shrinks.2 _ rel))

theorem sign_reply {f : CoreState} (ok : TInv d r T b)
    (next : Later d r T (askSign d r T m b) f) : signedAt f m = opening d r T m := by
  apply signedAt_eq d r T f m next.valid
  intro y g op
  have he := (askSign_ok d r T m b ok).1.trans op
  obtain ⟨i,t,_⟩ := etouch_props d m r T b ok
  exact next.grows.signed _ _ ((esignLookup_props i m t).2.2.2.2 y g he).1

abbrev Script := Adv Salt Message Answer
theorem later (p : Script) (n L : ℕ) (ok : TInv d r T b) :
    Later d r T b (erun d r T p n L b).1 := by
  induction n generalizing p b L with
  | zero => cases p <;> exact Later.start ok
  | succ n ih =>
    cases p with
    | done => exact Later.start ok
    | other k => exact ih k L ok
    | hq z a k =>
      rw [erun,(askHash_ok d r T z a b ok).1]
      exact (hash_later z a ok).append (ih _ L (hash_later z a ok).valid)
    | sign a k =>
      cases L with
      | zero => exact Later.start ok
      | succ L =>
        rw [erun,(askSign_ok d r T a b ok).1]
        exact (sign_later a ok).append (ih _ L (sign_later a ok).valid)

#print axioms later
end
end Uniform2754.Compiler.Channel
