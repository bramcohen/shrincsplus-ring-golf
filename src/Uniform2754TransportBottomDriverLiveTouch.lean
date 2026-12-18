import Uniform2754TransportBottomDriverLiveState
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
#print axioms lookup
end
end Uniform2754.Compiler.Channel.Live
