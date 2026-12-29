import RetainFrontCards0062752
import RetainRearCards0062752
import RetainRearCards0162752
import RetainRearCards0262752
import RetainRankCards0062752
import RetainRankCards0162752
import RetainPanelFees2752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

noncomputable def firstFront : Cards (PriceCache.readFront (tables 6)) :=
  (Cards.branch (fun | (d,m,r,b,_,_,_) => decide ((((d.val*16+m)*16+r)*16+b) < 2821))
    (Cards.leaf front0_7_0_5 front0_7_0_5_eq)
    (Cards.branch (fun | (d,m,r,b,_,_,_) => decide ((((d.val*16+m)*16+r)*16+b) < 3845))
      (Cards.leaf front0_11_0_5 front0_11_0_5_eq)
      (Cards.leaf front0_15_0_5 front0_15_0_5_eq)))

noncomputable def firstRear : Cards (PriceCache.readRear (tables 6)) :=
  (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 160))
    (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 80))
      (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 32))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 16))
          (Cards.leaf rear0_0_0_0 rear0_0_0_0_eq)
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 17))
            (Cards.leaf rear0_0_1_0 rear0_0_1_0_eq)
            (Cards.leaf rear0_0_1_1 rear0_0_1_1_eq)))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 48))
          (Cards.leaf rear0_0_2_0 rear0_0_2_0_eq)
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 49))
            (Cards.leaf rear0_0_3_0 rear0_0_3_0_eq)
            (Cards.leaf rear0_0_3_1 rear0_0_3_1_eq))))
      (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 112))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 81))
          (Cards.leaf rear0_0_5_0 rear0_0_5_0_eq)
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 96))
            (Cards.leaf rear0_0_5_1 rear0_0_5_1_eq)
            (Cards.leaf rear0_0_6_0 rear0_0_6_0_eq)))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 144))
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 113))
            (Cards.leaf rear0_0_7_0 rear0_0_7_0_eq)
            (Cards.leaf rear0_0_7_1 rear0_0_7_1_eq))
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 145))
            (Cards.leaf rear0_0_9_0 rear0_0_9_0_eq)
            (Cards.leaf rear0_0_9_1 rear0_0_9_1_eq)))))
    (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 225))
      (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 192))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 176))
          (Cards.leaf rear0_0_10_0 rear0_0_10_0_eq)
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 177))
            (Cards.leaf rear0_0_11_0 rear0_0_11_0_eq)
            (Cards.leaf rear0_0_11_1 rear0_0_11_1_eq)))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 209))
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 208))
            (Cards.leaf rear0_0_12_0 rear0_0_12_0_eq)
            (Cards.leaf rear0_0_13_0 rear0_0_13_0_eq))
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 224))
            (Cards.leaf rear0_0_13_1 rear0_0_13_1_eq)
            (Cards.leaf rear0_0_14_0 rear0_0_14_0_eq))))
      (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 320))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 240))
          (Cards.leaf rear0_0_14_1 rear0_0_14_1_eq)
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 241))
            (Cards.leaf rear0_0_15_0 rear0_0_15_0_eq)
            (Cards.leaf rear0_0_15_1 rear0_0_15_1_eq)))
        (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 576))
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 384))
            (Cards.leaf rear0_1_4_0 rear0_1_4_0_eq)
            (Cards.leaf rear0_1_8_0 rear0_1_8_0_eq))
          (Cards.branch (fun | (r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a) < 640))
            (Cards.leaf rear0_2_4_0 rear0_2_4_0_eq)
            (Cards.leaf rear0_2_8_0 rear0_2_8_0_eq))))))

noncomputable def firstRank : Cards (PriceCache.readRank (tables 6)) :=
  (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4097))
    (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 272))
      (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 256))
        (Cards.leaf rank0_0_0_0 rank0_0_0_0_eq)
        (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 257))
          (Cards.leaf rank0_1_0_0 rank0_1_0_0_eq)
          (Cards.leaf rank0_1_0_1 rank0_1_0_1_eq)))
      (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 273))
        (Cards.leaf rank0_1_1_0 rank0_1_1_0_eq)
        (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4096))
          (Cards.leaf rank0_1_1_1 rank0_1_1_1_eq)
          (Cards.leaf rank1_0_0_0 rank1_0_0_0_eq))))
    (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4354))
      (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4352))
        (Cards.leaf rank1_0_0_1 rank1_0_0_1_eq)
        (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4353))
          (Cards.leaf rank1_1_0_0 rank1_1_0_0_eq)
          (Cards.leaf rank1_1_0_1 rank1_1_0_1_eq)))
      (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4369))
        (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4368))
          (Cards.leaf rank1_1_0_2 rank1_1_0_2_eq)
          (Cards.leaf rank1_1_1_0 rank1_1_1_0_eq))
        (Cards.branch (fun | (s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j) < 4370))
          (Cards.leaf rank1_1_1_1 rank1_1_1_1_eq)
          (Cards.leaf rank1_1_1_2 rank1_1_1_2_eq)))))

theorem firstInputs :
    Cards.cached firstFront firstRear firstRank = tables 6 :=
  Cards.cached_eq _ _ _

theorem bottom7 (big : Bool) :
    Low.Vanishes 4 ((tables 6).front 0 7 0 5 big) := by
  have h : ∀ (g : Bool) (a j : Fin 4), j.val ≤ a.val →
      (tables 6).front 0 7 0 5 g a.val j.val = 0 := by decide +kernel
  intro a j ha hj
  exact h big ⟨a,ha⟩ ⟨j,by omega⟩ hj

theorem bottom11 (big : Bool) :
    Low.Vanishes 4 ((tables 6).front 0 11 0 5 big) := by
  have h : ∀ (g : Bool) (a j : Fin 4), j.val ≤ a.val →
      (tables 6).front 0 11 0 5 g a.val j.val = 0 := by decide +kernel
  intro a j ha hj
  exact h big ⟨a,ha⟩ ⟨j,by omega⟩ hj

theorem bottom15 (big : Bool) :
    Low.Vanishes 5 ((tables 6).front 0 15 0 5 big) := by
  have h : ∀ (g : Bool) (a j : Fin 5), j.val ≤ a.val →
      (tables 6).front 0 15 0 5 g a.val j.val = 0 := by decide +kernel
  intro a j ha hj
  exact h big ⟨a,ha⟩ ⟨j,by omega⟩ hj

end RetainPacked2752.ColdClip.Input6
