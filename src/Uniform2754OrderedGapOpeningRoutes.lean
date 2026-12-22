import Uniform2754OrderedGapOpening
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


namespace Opening

variable {cut : ℕ} (keep mask : ℕ → ℕ)

def target (k : ℕ) : Paired.Window := ⟨0,k,0,0,0,0,0⟩

def live (cut : ℕ) (keep : ℕ → ℕ) := (range (cut+1)).filter fun k => 0 < keep k

def targets (cut : ℕ) (keep : ℕ → ℕ) := (live cut keep).image target

abbrev sources (n u cut : ℕ) (keep mask : ℕ → ℕ) :=
  cells (range (cut+1)) (fun k => (team n u cut keep mask k).cutoff)

theorem source {k r : ℕ} (one : ∀ k ≤ cut, keep k ≤ 1) :
    (⟨k,r⟩ : Σ _ : ℕ, ℕ) ∈ sources n u cut keep mask ↔ k ∈ live cut keep ∧ r = 0 := by
  simp only [sources,cells,mem_sigma,mem_range,team,live,mem_filter]
  constructor
  · rintro ⟨h,l⟩
    have := one k (by omega)
    omega
  · omega

theorem fiber (n u : ℕ) (one : ∀ k ≤ cut, keep k ≤ 1)
    {k : ℕ} (hk : k ∈ live cut keep) :
    rowInputs n (sources n u cut keep mask)
      (fun j => (team n u cut keep mask j.1).row) (fun j => j.2) (target k) =
      {⟨k,0⟩} := by
  ext ⟨i,r⟩
  rw [rowInputs,mem_filter,source keep mask one,mem_singleton]
  constructor
  · rintro ⟨⟨_,rfl⟩,h⟩
    have e : i = k := congrArg Paired.Window.x h
    rw [e]
  · intro h
    cases h
    exact ⟨⟨hk,rfl⟩,by simp [team,route,Paired.origin,Single.scatter,target]⟩

def singleCheck (k X : ℕ) (t : ℕ → ℕ) :=
  _root_.Uniform2754.Small.Packed.Columns.covers (4*(k+1))
    (Radix.encode _root_.Uniform2754.Small.Packed.Columns.base (4*(k+1))
      (fun d => t d * 2^129))
    (strip X (Book.offset k 0) (4*(k+1)))

theorem routing (hc : cut ≤ n) (one : ∀ k ≤ cut, keep k ≤ 1)
    (t : Paired.Window → ℕ → ℕ)
    (small : ∀ k ∈ live cut keep, ∀ d < 4*(k+1), t (target k) d ≤ 2^104)
    (test : ∀ k ∈ live cut keep, singleCheck k
      ((team n u cut keep mask k).sent n u 0) (t (target k))) :
    Routing n (sources n u cut keep mask) (fun j => (team n u cut keep mask j.1).row)
      (fun j => (team n u cut keep mask j.1).sent n u 0) (fun j => j.2)
      (targets cut keep) t := by
  constructor
  · rintro ⟨k,r⟩ h
    obtain ⟨hk,rfl⟩ := (source keep mask one).mp h
    have := mem_range.mp (mem_filter.mp hk).1
    change k + 0 ≤ n
    omega
  · rintro ⟨k,r⟩ h
    exact Team.sent_fit _ _ _ _ _ (mem_range.mp (mem_sigma.mp h).2)
  · rintro ⟨k,r⟩ h absent
    obtain ⟨hk,rfl⟩ := (source keep mask one).mp h
    exact False.elim (absent (mem_image.mpr ⟨k,hk,by
      simp [target,route,team,Single.scatter,Paired.origin]⟩))
  · intro q h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    rw [fiber keep mask n u one hk,card_singleton]
    decide
  · intro q h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact small k hk
  · intro q h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    rw [fiber keep mask n u one hk]
    unfold checkRow
    simp only [sum_singleton]
    exact test k hk

#print axioms routing
end Opening

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
