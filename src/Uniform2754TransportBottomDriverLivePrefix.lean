import Uniform2754TransportBottomDriverReadout
import Alias29ColumnCache
import Uniform2754TransportBottomDriverRecoveredStates
namespace Uniform2754.Compiler.Channel.Live
noncomputable section
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

abbrev Status := MState Salt Answer
inductive Ahead : Status → Status → Prop
  | same (x) : Ahead x x
  | new (x) : Ahead .untouched x
  | early (x g k) : Ahead (.hidden x) (.earlyHit x g k)
  | late (x g k) : Ahead (.hidden x) (.signedEarly x g k)
  | issue (x g) : Ahead (.hidden x) (.signedFresh x g)
  | upgrade (x g k) : Ahead (.earlyHit x g k) (.signedEarly x g k)
theorem Ahead.trans {x y z : Status} (a : Ahead x y) (b : Ahead y z) : Ahead x z := by
  cases a with
  | same => exact b
  | new => exact .new _
  | early => cases b <;> constructor
  | late | issue | upgrade => cases b <;> constructor
theorem Ahead.fixed {x y : Status} (a : Ahead x y) (h : x ≠ .untouched) :
    y ≠ .untouched ∧ y.hon = x.hon := by
  cases a <;> simp_all only [MState.hon, ne_eq, not_false_eq_true, and_self, true_and,
    reduceCtorEq, not_true_eq_false]
structure Later (b c : CoreState) : Prop where
  mst : ∀ m, Ahead (b.mst m) (c.mst m)
  cache : ∀ x g, b.cache x = some g → c.cache x = some g
theorem Later.refl (b : CoreState) : Later b b := ⟨fun _ => .same _,fun _ _ h => h⟩
theorem Later.trans (a : Later b c) (d : Later c f) : Later b f :=
  ⟨fun m => (a.mst m).trans (d.mst m),fun x g h => d.cache x g (a.cache x g h)⟩

def Stored (b : CoreState) (r : Salt) (m : Message) (a : Option Answer) : Prop :=
  (b.mst m ≠ .untouched ∧ (b.mst m).hon ≠ some r ∧ b.cache (r,m) = some a) ∨
  (∃ g, (b.mst m).hon = some r ∧ (b.mst m).dig = some g ∧ a = some g)
def Issued (b : CoreState) (m : Message) (a : Option (Salt × Answer)) : Prop :=
  (b.mst m = .noHon ∧ a = none) ∨
  ∃ x g, (b.mst m = .signedFresh x g ∨ ∃ k, b.mst m = .signedEarly x g k) ∧ a = some (x,g)
theorem Later.stored (t : Later b f) {a} (h : Stored b r m a) :
    digestAt f r m = a := by
  unfold digestAt
  rcases h with ⟨e,u,j⟩ | ⟨g,i,j,rfl⟩
  · rw [(t.mst m).fixed e |>.2, if_neg u,t.cache _ _ j]; rfl
  have eq : (f.mst m).hon = some r ∧ (f.mst m).dig = some g := by
    generalize hb : b.mst m = y at i j
    have z := t.mst m
    rw [hb] at z
    generalize f.mst m = w at z ⊢
    cases z <;> simp_all only [MState.hon,MState.dig,reduceCtorEq,and_self]
  rw [if_pos eq.1,eq.2]
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

def Ext (k l : Cache) := ∀ x g, k x = some g → l x = some g
theorem Ext.write {k : Cache} (x : Salt × Message) (g : Option Answer) (miss : k x = none) :
    Ext k (Function.update k x (some g)) := by
  intro y a eq
  by_cases h : y = x
  · subst y; rw [miss] at eq; contradiction
  rw [Function.update_of_ne h,eq]

theorem walk_ext (n i : ℕ) (k : Cache) :
    ∀ z ∈ support (ShrincsGolfCandidate.Bgs4.Ext2899.R97.walk d m r n i k), Ext k z.2 := by
  induction n generalizing i k with
  | zero =>
    intro z hz
    simp only [ShrincsGolfCandidate.Bgs4.Ext2899.R97.walk,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact fun _ _ e => e
  | succ n ih =>
    intro z hz
    rw [ShrincsGolfCandidate.Bgs4.Ext2899.R97.walk] at hz
    cases e : k (d.line r i,m) with
    | some a => rw [e] at hz; exact ih _ _ _ hz
    | none =>
      rw [e] at hz
      simp only [mem_support_bind_iff] at hz
      obtain ⟨v,_,hv⟩ := hz
      cases v with
      | true =>
        simp only [ite_true,support_pure,Set.mem_singleton_iff] at hv
        subst z
        exact fun _ _ h => h
      | false =>
        simp only [Bool.false_eq_true,if_false] at hv
        exact fun x g h => ih _ _ z hv x g (Ext.write _ _ e x g h)

theorem touched (hc : c ∈ support (touch d m b)) :
    Later b c ∧ c.mst m ≠ .untouched := by
  unfold touch at hc
  cases e : b.mst m with
  | untouched =>
    rw [e] at hc
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hc
    obtain ⟨x,_,z,hz,rfl⟩ := hc
    refine ⟨⟨?_,walk_ext d x m _ _ _ z hz⟩,?_⟩
    · intro y
      by_cases hy : y = m
      · subst y; rw [e]; exact .new _
      simp only [Function.update_of_ne hy]
      exact .same _
    · cases z.1 <;> simp
  | _ =>
    simp only [e,support_pure,Set.mem_singleton_iff] at hc
    subst c
    exact ⟨.refl _,by simp [e]⟩

def Lookup (b : CoreState) (r : Salt) (m : Message) : HqPre Salt Message Answer → Prop
  | .early x c => Later b c ∧ r = x ∧ c.mst m = .hidden x
  | .fin a c => Later b c ∧ Stored c r m a

theorem fresh (v : b.mst m ≠ .untouched) (e : (b.mst m).hon ≠ some r)
    {p} (hp : p ∈ support (hqLookup.hqFresh d r m b)) : Lookup b r m p := by
  unfold hqLookup.hqFresh at hp
  cases h : b.cache (r,m) with
  | some g =>
    simp only [h,support_pure,Set.mem_singleton_iff] at hp
    subst p
    exact ⟨.refl _,.inl ⟨v,e,h⟩⟩
  | none =>
    rw [h] at hp
    simp only [mem_support_bind_iff] at hp
    obtain ⟨a,_,ha⟩ := hp
    cases a with
    | false =>
      simp only [Bool.false_eq_true,if_false,support_pure,Set.mem_singleton_iff] at ha
      subst p
      exact ⟨⟨fun _ => .same _,Ext.write _ _ h⟩,.inl ⟨v,e,Function.update_self ..⟩⟩
    | true =>
      simp only [ite_true,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ha
      obtain ⟨g,_,rfl⟩ := ha
      exact ⟨⟨fun _ => .same _,Ext.write _ _ h⟩,.inl ⟨v,e,Function.update_self ..⟩⟩

theorem lookup (v : b.mst m ≠ .untouched) {p} (h : p ∈ support (hqLookup d r m b)) :
    Lookup b r m p := by
  unfold hqLookup at h
  cases e : b.mst m <;> rw [e] at h
  · contradiction
  · exact fresh d r m v (by simp [e,MState.hon]) h
  all_goals
    simp only [] at h
    split_ifs at h with hr
    case neg => exact fresh d r m v (by simp [e,MState.hon,Ne.symm hr]) h
    simp only [support_pure,Set.mem_singleton_iff] at h
    subst p
  · exact ⟨.refl _,hr,e⟩
  all_goals
    exact ⟨.refl _,.inr ⟨_,by simp [e,MState.hon,hr],by simp [e,MState.dig],rfl⟩⟩
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

theorem Later.issued (t : Later b f) {a} (h : Issued b m a) : signedAt f m = a := by
  have eq := t.mst m
  unfold signedAt IsSignedAt
  rcases h with ⟨e,rfl⟩ | ⟨x,g,(e|⟨k,e⟩),rfl⟩ <;> rw [e] at eq <;>
    generalize f.mst m = y at eq ⊢ <;> cases eq <;> simp [MState.hon,MState.dig]

theorem status {m : Message} {b c : CoreState} (t : Status)
    (e : c.mst = Function.update b.mst m t) (a : Ahead (b.mst m) t) (h : c.cache = b.cache) :
    Later b c := by
  refine ⟨?_,fun _ _ r => by rw [h]; exact r⟩
  intro y
  rw [e]
  by_cases v : y = m
  · subst y; rw [Function.update_self]; exact a
  rw [Function.update_of_ne v]; exact .same _

theorem read_step {p} (hp : p ∈ support (hqStep d r m s)) :
    Later s.core p.2.core ∧ Stored p.2.core r m p.1 := by
  unfold hqStep hqPre at hp
  simp only [mem_support_bind_iff] at hp
  obtain ⟨a,⟨z,hz,ha⟩,h⟩ := hp
  have ⟨t,v⟩ := touched d m hz
  have e := lookup d r m v ha
  cases a with
  | fin y c =>
    simp only [support_pure,Set.mem_singleton_iff] at h
    subst p
    exact ⟨t.trans e.1,e.2⟩
  | early x c =>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨y,_,rfl⟩ := h
    have he := e.2.2
    have er := e.2.1
    subst r
    refine ⟨(t.trans e.1).trans ?_,.inr ⟨y.1,?_,?_,rfl⟩⟩
    · refine' status (m:=m) _ ?_ ?_ ?_ <;> try rfl
      rw [he]; exact .early .. 
    all_goals simp [earlyUpd,MState.hon,MState.dig]

theorem sign_step {p} (hp : p ∈ support (signStep d m s)) :
    Later s.core p.2.core ∧ Issued p.2.core m p.1 := by
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  obtain ⟨a,⟨z,hz,rfl⟩,h⟩ := hp
  have ⟨t,v⟩ := touched d m hz
  unfold signLookup at h
  cases e : z.mst m with
  | untouched => contradiction
  | hidden x =>
    simp only [e,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨y,_,rfl⟩ := h
    refine ⟨t.trans ?_,.inr ⟨x,y.1,.inl ?_,rfl⟩⟩
    · refine' status (m:=m) _ ?_ ?_ ?_ <;> try rfl
      rw [e]; exact .issue ..
    simp [freshUpd]
  | earlyHit x g k =>
    simp only [e,support_pure,Set.mem_singleton_iff] at h
    subst p
    refine ⟨t.trans ?_,.inr ⟨x,g,.inr ⟨k,Function.update_self ..⟩,rfl⟩⟩
    refine' status (m:=m) _ ?_ ?_ ?_ <;> try rfl
    rw [e]; exact .upgrade ..
  | noHon =>
    simp only [e,support_pure,Set.mem_singleton_iff] at h
    subst p
    exact ⟨t,.inl ⟨e,rfl⟩⟩
  | signedFresh x g =>
    simp only [e,support_pure,Set.mem_singleton_iff] at h
    subst p
    exact ⟨t,.inr ⟨x,g,.inl e,rfl⟩⟩
  | signedEarly x g k =>
    simp only [e,support_pure,Set.mem_singleton_iff] at h
    subst p
    exact ⟨t,.inr ⟨x,g,.inr ⟨k,e⟩,rfl⟩⟩

theorem other_step {y} (h : y ∈ support (otherStep d s)) : Later s.core y.core := by
  simp only [otherStep,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨v,_,rfl⟩ := h
  exact ⟨fun _ => .same _,fun _ _ r => r⟩
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

theorem run_later (p : Script) (n L : ℕ) {y} (h : y ∈ support (run d p n L s)) :
    Later s.core y.core := by
  induction n generalizing s p L with
  | zero =>
    cases p <;> simp only [run,support_pure,Set.mem_singleton_iff] at h <;> subst y <;> exact .refl _
  | succ n ih =>
    cases p with
    | done =>
      simp only [run,support_pure,Set.mem_singleton_iff] at h
      subst y
      exact .refl _
    | other k =>
      rw [run,mem_support_bind_iff] at h
      obtain ⟨z,hz,h⟩ := h
      exact (other_step d hz).trans (ih _ _ h)
    | hq x a k =>
      rw [run,mem_support_bind_iff] at h
      obtain ⟨z,hz,h⟩ := h
      exact (read_step d x a hz).1.trans (ih _ _ h)
    | sign a k =>
      cases L with
      | zero =>
        simp only [run,support_pure,Set.mem_singleton_iff] at h
        subst y
        exact .refl _
      | succ L =>
        rw [run,mem_support_bind_iff] at h
        obtain ⟨z,hz,h⟩ := h
        exact (sign_step d a hz).1.trans (ih _ _ h)
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
variable {sz : Sizes} {D : Type} (c : Channel sz D) (x : D → Label)
    (decode : Query → Option (Salt × Message))
    (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (n L j : ℕ) (state : State) (F : List (RunState sz D) → ℝ≥0∞)

def EV (p : Script) := expectedValue (run d p n L state) 
def pay := EV d n L state (c.proj x decode t es rel).player (fun y =>
  F (c.prefixOf x decode (fun z => digestAt y.core z.1 z.2) (signedAt y.core) (j+1) t es rel L))
def prepend (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (F : List (RunState sz D) → ℝ≥0∞) : List (RunState sz D) → ℝ≥0∞ :=
  fun l => F (((t,es),rel)::l)

theorem congrEV {α : Type} (p : ProbComp α) {l v : α → ℝ≥0∞}
    (eq : ∀ a ∈ support p, l a = v a) : expectedValue p l = expectedValue p v :=
  le_antisymm (expectedValue_mono_of_support (fun a h => (eq a h).le))
    (expectedValue_mono_of_support (fun a h => (eq a h).ge))

theorem pay_zero :
    pay d c x decode t es rel n L 0 state F =
      F (match t with
        | .done _ => []
        | .sign .. => if L = 0 then [] else [((t,es),rel)]
        | .ask .. => [((t,es),rel)]) := by
  unfold pay EV
  refine Eq.trans ?_ (expectedValue_const (mx:=run d (c.proj x decode t es rel).player n L state) (by simp) _)
  apply congrEV
  intro y _hy
  cases t with
  | done => rfl
  | ask q k =>
    simp only [prefix_succ,step]
    cases decode q <;> rfl
  | sign => cases L <;> rfl

theorem pay_hash (q : Query) (k : BitVec 256 → Raw sz Bool) (e : decode q = some (r,m)) :
    pay d c x decode (.ask q k) es rel (n+1) L (j+1) state F =
      expectedValue (hqStep d r m state) fun p =>
        let a := (cached q es).getD (c.fiber es q (PublicRun.visible x rel) p.1)
        pay d c x decode (k a) (.read q a :: es) rel n L j p.2 (prepend (.ask q k) es rel F) := by
  unfold pay EV
  rw [ask_proj]
  simp only [prefix_succ,step,e,frame_branch,run,expectedValue_bind,prefixAsk]
  apply congrEV
  intro p hp
  apply congrEV
  intro y hy
  have he := (run_later d _ _ _ hy).stored r m (read_step d r m hp).2
  rw [he]
  rfl

theorem pay_other (q : Query) (k : BitVec 256 → Raw sz Bool) (e : decode q = none) :
    pay d c x decode (.ask q k) es rel (n+1) L (j+1) state F =
      expectedValue (otherStep d state) fun p =>
        let a := (cached q es).getD (c.other es q (PublicRun.visible x rel))
        pay d c x decode (k a) (.read q a :: es) rel n L j p (prepend (.ask q k) es rel F) := by
  unfold pay EV
  rw [ask_proj]
  simp only [prefix_succ,step,e,ordinary_branch,run,expectedValue_bind,prefixAsk]
  rfl

theorem pay_sign (k : Option (Signature sz) → Raw sz Bool) :
    pay d c x decode (.sign m k) es rel (n+1) (L+1) (j+1) state F =
      expectedValue (signStep d m state) fun p =>
        let y := fun i => rel i || c.grant es m i
        let a := c.payload es m (PublicRun.visible x y) p.1
        pay d c x decode (k a) (.issue m a :: es) y n L j p.2 (prepend (.sign m k) es rel F) := by
  unfold pay EV
  rw [sign_proj]
  simp only [prefix_succ,step,sign_branch,run,expectedValue_bind]
  apply congrEV
  intro p hp
  apply congrEV
  intro y hy
  have he := (run_later d _ _ _ hy).issued m (sign_step d m hp).2
  rw [he]
  rfl
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
variable {sz : Sizes} {D : Type} (c : Channel sz D) (x : D → Label)
    (decode : Query → Option (Salt × Message))
    (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (n L j : ℕ) (state : State) (F : List (RunState sz D) → ℝ≥0∞)

structure Agrees (c v : Channel sz D) (i : ℕ) : Prop where
  grant : ∀ h : History sz, h.length < i → c.grant h = v.grant h
  payload : ∀ h : History sz, h.length < i → c.payload h = v.payload h
  fiber : ∀ h : History sz, h.length < i → c.fiber h = v.fiber h
  other : ∀ h : History sz, h.length < i → c.other h = v.other h

theorem pay_same (v : Channel sz D) (i : ℕ) (ok : Agrees c v i) (enough : j < n)
    (bound : es.length + j ≤ i) (safe : t.Safe L) :
    pay d c x decode t es rel n L j state F = pay d v x decode t es rel n L j state F := by
  induction j generalizing t es rel n L state F with
  | zero => rw [pay_zero,pay_zero]
  | succ j ih =>
    have before : es.length < i := by omega
    cases n with
    | zero => omega
    | succ n =>
      cases t with
      | done => rfl
      | ask q k =>
        cases e : decode q with
        | none =>
          rw [pay_other (e:=e),pay_other (e:=e)]
          simp only [ok.other es before]
          apply congrEV
          intro y _
          exact ih _ _ _ _ _ _ _ (by omega) (by simp;omega) (safe _)
        | some z =>
          rcases z with ⟨r,m⟩
          rw [pay_hash (e:=e),pay_hash (e:=e)]
          simp only [ok.fiber es before]
          apply congrEV
          intro p _
          exact ih _ _ _ _ _ _ _ (by omega) (by simp;omega) (safe _)
      | sign m k =>
        cases L with
        | zero => exact False.elim safe
        | succ L =>
          rw [pay_sign,pay_sign]
          simp only [ok.grant es before,ok.payload es before]
          apply congrEV
          intro p _
          exact ih _ _ _ _ _ _ _ (by omega) (by simp;omega) (safe _)
end
end Uniform2754.Compiler.Channel.Live
