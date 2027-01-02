import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell7_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `7_16`. -/
def valT_7_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 5 k' then
                    0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x3316c8cf4525078cab8c0207383e23961300b35deed8c73f2b54c720cf36d
                  else
                    0x132f7e5e1ebca5e2385d9da0debba73a553dbd3eedd2f36e9c2a3b856e2ae
                else
                  if natLeBool 1 k' then
                    0xb91430729e713cb73272c231758f22b7baec5c7bf04f94997191cbd3f52
                  else
                    0xdcb3308bf9ef15ec311de4ecac08437eb828eb314ae2e117b20ad3390
            else 0
          else
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x346421aeb45d24b9f31baa191ccee5f4967ebac411ac4aca1ad04a020c37
                  else
                    0x1d494bdcf90ba2b2bbe64c1ed83f22e5d6b1c1b664ae21d0287234d65f71
                else
                  if natLeBool 5 k' then
                    0xf0bb7e81ad929d5bc197199976986cc12e2ecbc5a62ea680d91d5041d0f
                  else
                    0x6bdf055f41c428d47f051c3ccf598195723dfcf2be424b35b473c21e96a
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x2553b0c5145da1a747e9c248ece2e414cc619b099dca26c7cbf5c58ac5b
                  else
                    0x6e57e43d9d7863e75aabaf2aa135d460327ff13eff9fee96e418ad390f
                else
                  if natLeBool 1 k' then
                    0x2682baf11b341adad9d0cd32a7cd020f8a861f08eef16835044a0fb30
                  else
                    0x6f13b584bba921a8b4896d75482650a7cf2439f29f717f3d0ac2d9
            else 0
        else
          if natLeBool (k' + 1) 8 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  0x15426f0d9fa678b7fce67dcfe77ec23b2616889170a3866faa5c71dfd9
                else
                  0xb67435cb3815db8b307d161d12f027029229741efeb114e7e2fe65fae
              else
                if natLeBool 5 k' then
                  0x592278e50fe1e5ae151b87f1d5ab147c9f8122655fb3b59c980344c66
                else
                  0x257509c747410a144c848092eb8b825cf6392eab5f850bcbba7c45c8d
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0xbdeb20e01e4dd0034a256df60c43de27d01cba3b6ece03b2a62fa4ac
                else
                  0x1eded66f355d5ff8ddab7ebabb8a14a4d9d6739aae595bdaed8ade3b
              else
                if natLeBool 1 k' then
                  0xa1c25264a229d5b1e4b9fb311dc71a56a53cf3ea33f56a99c1b391
                else
                  0x1b078938e0565070c73c2ab528be4c193a9f021128f4f6abc0d1
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x63f0c130331954b0d12ff9da0f2731087794b2c4707fcbf00f15dc9
                  else
                    0x350583336d884234c9755c7921398e9bf810b3cc5c1e3f41e39ec40
                else
                  if natLeBool 5 k' then
                    0x19971cc65b7aff7d572c21edf648905a2fdcb10f6acea8dca0523c2
                  else
                    0xa9b43f0851dd4c861b3cffec8f681f100716a0ac6251db198b8b96
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x34eb1b26e1ea6599fb437aba41e966eebba2de5f037cf575012fce
                  else
                    0x873d17910ed39eec0b2ba80c509e91542796ffde4001e8e799cfd
                else
                  if natLeBool 1 k' then
                    0x2c16de20b391ff8c09928385100baa0dcc2fd67485ba518770be
                  else
                    0x745beec677cd81fb49bc91f4c64be182c26406d8c8624f91e
            else 0
          else
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1b2ea0ac0ab59b23cd4140be7e883c6c332ca7b3d7133e2a99e25
                  else
                    0xe5ab63f1033395c3869cb70cde4497333a970560509d8d3b6c0f
                else
                  if natLeBool 5 k' then
                    0x6e28d9fc4d627d869f8691ebd2e827b5fb329ef46dbd73feff32
                  else
                    0x2d3bc380558dfe732010df85f750e9d87e7bc8a7f15d327546e4
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xdde31571d7c81540c54a0a4e95d2005f7f1a6a6bf6c542ca574
                  else
                    0x220bdb2b341b0f19cc69d524d0fa0da5eb6fc876eaf4a0f7fa2
                else
                  if natLeBool 1 k' then
                    0xb1bb3a88141c709e84d2b56f38a11662981cea358a12fb825
                  else
                    0x1ebba0ebcf92a781de49b50e78765ff411007b96270e371
            else 0
        else
          if natLeBool (k' + 1) 8 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  0x6f633fc0ce04bb2f019c2d48850cd12fff917e83463ed7813f
                else
                  0x3aa4feba8e7cc971164531573ecf71d2711b9d5ebac100c967
              else
                if natLeBool 5 k' then
                  0x1c091138c446ec222ac5f9008731ae355322804770e748bcbc
                else
                  0xb784b8e60b848fe052281fc955ec063a9f89266d8179fabe7
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0x380cfe4d3684888382a20dd76dcbc9c56a94a4155d86b0859
                else
                  0x89568c74b0a309d2afb3cab88e2eeb17799f19a31ac544e8
              else
                if natLeBool 1 k' then
                  0x2ccffe07e54d4359cbfd20e1cf9cd5092a3ba56ea353a5e
                else
                  0x7be9e6e1b1f3ac376e8ef7ea151ff3250cf42ee02cdb
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1c1cd0777d3bd8ff93238d70f9d4fd9d4f20cd5fdc3bff91
                  else
                    0xecc2f466913f526ff1396735bf500bb541c8f0672990db3
                else
                  if natLeBool 5 k' then
                    0x7128e4dccc2ad9555f6dc758e155c8cf94b685171e8152f
                  else
                    0x2e49279c8a3d193ba5ad49f3b28703ac0188b1c81eb8131
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xe22452a330bc999a26959dcb1749bec00c201fcd1d3a80
                  else
                    0x22a0cf9544d394aa106fa36ffa81aa3fc777440deaedab
                else
                  if natLeBool 1 k' then
                    0xb4c829384f020925176b2f0e63349c94e992e784bd62
                  else
                    0x1f3e27fd627bce10384d694d9efb42100cb964fa90
            else 0
          else
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x716afc43176e1703772b73747b875adff163dbc6beb56
                  else
                    0x3bb33276645c2c29fd1c93e750648c37a5e9e9d1ec96d
                else
                  if natLeBool 5 k' then
                    0x1c88a1b7997bf8d452372a2fe7b2af6b22006729be19d
                  else
                    0xbabdb3e54d394ca630f1dcdc79dd0e6d54742b6c3a1f
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x39067bdef132919188fe682e550c5d20fc6b8c755d29
                  else
                    0x8bb97221304c26231285876a3fbbf80a5d9dfd64330
                else
                  if natLeBool 1 k' then
                    0x2d94ffb62f4b1506845d430362b8e5c237fd93475f
                  else
                    0x7e0a287e7d3f217ea7262e2d33c2ab32184e78f
            else 0
        else
          if natLeBool (k' + 1) 8 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  0x1c99e714def6c81a317dd876eb8e22f1fb272d6fcc1
                else
                  0xf0ef93343094ef6414c199a0e69443f1c41907241a
              else
                if natLeBool 5 k' then
                  0x73307e1915ac6c42b0c9a5594df8a8a24738f4c29f
                else
                  0x2f22694a3f5f0a89e41b07c8ecc730f60f624266c8
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0xe6722675a36bc55da022362c4d4daef519b2e97f6
                else
                  0x2356127d861e9359318e5c5974f0cc402b0e7b785
              else
                if natLeBool 1 k' then
                  0xb7e8abb5ac93637219a8002bb1fa6a359f1ad6d
                else
                  0x1fc81d70fc1c9054252662b5f35734979a3f0
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x73a557b92eac05b0bae264c81435dfb9b89ef191
                  else
                    0x3ce7fdb9c0015e7588542d4868379e1041991774
                else
                  if natLeBool 5 k' then
                    0x1d2104886ea400f4f6c926798d2943b079906dcf
                  else
                    0xbec98315579a229f043562a2b3082c471f2f38e
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x3a5598e550fe27bc391778d5eb540c457644a24
                  else
                    0x8f415d0b36ff1195c43d7c760884c3d559e49f
                else
                  if natLeBool 1 k' then
                    0x2e72e442a61fbf779eabeca9c893b44828e8c
                  else
                    0x805dd91569795ed26db8cd950ee5321c9c
            else 0
          else
            if natLeBool (k' + 1) 8 then
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1dd9da8491272f181bff5e0b096f9359911a06
                  else
                    0xfb54d842054e975f68e107c6926291293ae2d
                else
                  if natLeBool 5 k' then
                    0x7836a3ff4ef2fd232864d9c19aaa3260831d4
                  else
                    0x314ecb441b0cff7de79a829d8475e1c40c306
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xf2b46035fd2bdd89c876ebc59ea236246f38
                  else
                    0x259c5a84082ae5852c1397de74ea5a52182f
                else
                  if natLeBool 1 k' then
                    0x5df2e2400bdb3fd387a9e7f0359c427e5a
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 8 then
            if natLeBool 4 k' then
              if natLeBool 6 k' then
                if natLeBool 7 k' then
                  0x77250456b98c7f68e8b70ab656fc6f958a2
                else
                  0x3dcbbcddedd9c39d790643f1a2f2d577f56
              else
                if natLeBool 5 k' then
                  0x1cee3048d05bcb94c2e1799be51628a8220
                else
                  0xb73b0fc059396cc9b843521a24c757f9a3
            else
              if natLeBool 2 k' then
                if natLeBool 3 k' then
                  0x347a3e77741c10d3f6839962043f82ac36
                else
                  0x6982cdcf86974b071d9910be991535866
              else
                if natLeBool 1 k' then
                  0xd6e52ef4141cbd38c73a48bb579f8a6
                else
                  0x0
          else 0
  else 0

theorem seed_ok_7_16 :
    ((List.range (7 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (7 - k')) (valT_7_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_7_16 :
    checkBlockStep fullLow 7 16 0 (valT_7_16 0) (valT_7_16 1) = true := by
  decide +kernel

theorem blk1_ok_7_16 :
    checkBlockStep fullLow 7 16 1 (valT_7_16 1) (valT_7_16 2) = true := by
  decide +kernel

theorem blk2_ok_7_16 :
    checkBlockStep fullLow 7 16 2 (valT_7_16 2) (valT_7_16 3) = true := by
  decide +kernel

theorem blk3_ok_7_16 :
    checkBlockStep fullLow 7 16 3 (valT_7_16 3) (valT_7_16 4) = true := by
  decide +kernel

theorem blk4_ok_7_16 :
    checkBlockStep fullLow 7 16 4 (valT_7_16 4) (valT_7_16 5) = true := by
  decide +kernel

theorem blk5_ok_7_16 :
    checkBlockStep fullLow 7 16 5 (valT_7_16 5) (valT_7_16 6) = true := by
  decide +kernel

theorem blk6_ok_7_16 :
    checkBlockStep fullLow 7 16 6 (valT_7_16 6) (valT_7_16 7) = true := by
  decide +kernel

theorem blk7_ok_7_16 :
    checkBlockStep fullLow 7 16 7 (valT_7_16 7) (valT_7_16 8) = true := by
  decide +kernel

theorem blk8_ok_7_16 :
    checkBlockStep fullLow 7 16 8 (valT_7_16 8) (valT_7_16 9) = true := by
  decide +kernel

theorem blk9_ok_7_16 :
    checkBlockStep fullLow 7 16 9 (valT_7_16 9) (valT_7_16 10) = true := by
  decide +kernel

theorem blk10_ok_7_16 :
    checkBlockStep fullLow 7 16 10 (valT_7_16 10) (valT_7_16 11) = true := by
  decide +kernel

theorem blk_all_ok_7_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 7 16 b (valT_7_16 b) (valT_7_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_7_16
  · exact blk1_ok_7_16
  · exact blk2_ok_7_16
  · exact blk3_ok_7_16
  · exact blk4_ok_7_16
  · exact blk5_ok_7_16
  · exact blk6_ok_7_16
  · exact blk7_ok_7_16
  · exact blk8_ok_7_16
  · exact blk9_ok_7_16
  · exact blk10_ok_7_16

theorem root_ok_7_16 :
    ((List.range (7 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_7_16 0 k') ((fun _ => 0) k') else true) = true := by
  decide +kernel

theorem rad_ok_7_16 :
    checkCellRadii fullLow 7 16 valT_7_16 Cell7_16.rad7_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(7, 16)`. -/
theorem cellScalar_ok_7_16 :
    checkCellScalar fullLow 7 16 valT_7_16 (fun _ => 0) Cell7_16.rad7_16 = true :=
  cellScalar_of_parts seed_ok_7_16 blk_all_ok_7_16 root_ok_7_16 rad_ok_7_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell7_16.rad7_16` for Product cell `(7, 16)`. -/
theorem fullRadius_7_16 {b : ℕ} (hb : b < 11)
    (s : Fin 7 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_7_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell7_16.rad7_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 7 ≤ 28)
    cellScalar_ok_7_16 hb s hk8

end

#print axioms seed_ok_7_16
#print axioms blk0_ok_7_16
#print axioms blk1_ok_7_16
#print axioms blk2_ok_7_16
#print axioms blk3_ok_7_16
#print axioms blk4_ok_7_16
#print axioms blk5_ok_7_16
#print axioms blk6_ok_7_16
#print axioms blk7_ok_7_16
#print axioms blk8_ok_7_16
#print axioms blk9_ok_7_16
#print axioms blk10_ok_7_16
#print axioms blk_all_ok_7_16
#print axioms root_ok_7_16
#print axioms rad_ok_7_16
#print axioms cellScalar_ok_7_16
#print axioms fullRadius_7_16
end Uniform2754.ChainDetailed.Product
