import Uniform2754TransportBottomDriverLiveTouch
namespace Uniform2754.Compiler.Channel.Live
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
noncomputable section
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
#print axioms read_step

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
#print axioms sign_step
end
end Uniform2754.Compiler.Channel.Live
