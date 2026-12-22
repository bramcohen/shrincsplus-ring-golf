import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N73

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,73,29⟩
def factors := Factors.ofNum 4251 5054 4398

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d33d7521f786b4c000000000000000000000000000000000000d53d7521f786b4c000000000000000000000000000000000000d73d7521f786b4c00cf8cd26a756861f00cf3d7521f786b4c00d18cd26a756861f00d13d7521f786b4c00d38cd26a756861f00d33d7521f786b4c00d58cd26a756861f00d53d7521f786b4c00d78cd26a756861f00d73d7521f786b4c00d98cd26a756861f00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨41,65538,0xd571c3cb869c04e00d543b2aee8a6ebb00d5ed883c9eb980c00d5b029e62ac589800d748f72a1d07ad900d71ea4d3e8d8d3300d7b53976cb9ed9600d7774452fff655300d91c36918abf4bf00d7c362cb2b90b4b00d92021e29fa1e0000d33df45010c9a91⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨34,65538,0xd77cdfc92eae56900d77f68f34ef58aa00d781134d9a4c69700d74503d4359cb8b00d75247fe5339ed400d759d714e7f90e700d33c9a38801e21200d51f0656e73118c00d564e3bde54167f00db7dd0ab331026200d75f045d3cc70f000db9f35a26d9cc8300d77b485b27beadf00dbb21bad0c911f500d78235c63df590500dba4f0451dbee7700d75ea304edaedb500db4b1c9ce89e20000d58fa5c1c0d6f7600d7577fc3a870b4e00cf227b9f828cf5200d77797ad72fef0600d77a20d7934624900d77bcb31de9d03600d73fe78bd50428400d74d2bb5f2a15ce00d754bacc87607e000d32c63a36cc752800d516eb0c5d85b1700d55cc8735b9600b00d90413f759bda0f00d75a6bca2df958900d91b335dfd69d7d00d77640ba571c89300d9288b90cdfa43b00d77cedaa82462a400d9203d4107a44c400d75986bc8d164ae00d7c4e634ef0fcc500d5878a77372b90200d3bcf401dc57a3800cf0ecaca4f1228d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨41,68902,0xd70f8e0b934ee4d00d711ffa640ee5910000000000000000000d5620d92a66808300d573819117314510000000000000000000d147eb7dc3658d200d1f1a64b573366e00dba0ea7413964bd00d76d78997d28f9800db831534ef0bf4a00d74e57b38ac3e3c00db4f79e7c5187f500d713ac965bb295c00db03edd317c758a00d57ed3071cc3f0500d9350b9c4225c9700d33b4aa6aa9ac3c00d3a76ea1f44d13f00cbc431071c68f020000000000000000000d70616b4e3b2dea00d708807e74277de0000000000000000000d5505333a144f5d00d56192c0b4f89970000000000000000000d10ca6bf73c573a00d1b3e253713cc3d00d91ebc22dd9500100d763487695d8f1300d90afcfce40628500d7446206a4aabd700d7d00e9d8accfa300d70a281b3677a3300d768f17307bff7900d56cc2ef796f23c00d5ada933746e73300d31ba50fb5eacd800d11ec78bd76686000cb143b73b65a455⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨39,76186,0xd5209ab064748f1000000000000000000000000000000000000d34cca46b53245b000000000000000000000000000000000000cf58500c9028dd700db212a98c05028e00d5e9fa1eba0e97b00d9e50324d399ff800d592d1244ebeacc00d975fc04929f96d00d5233a92353dfff00d7fc8b7c777db5e00d35c0fb007e159000d7036aaf171d63200cfd6f8bd6e632bc00d1493244075734e00c9321925dffd3f6000000000000000000000000000000000000d50a4ff9109816f000000000000000000000000000000000000d326a16502b9a26000000000000000000000000000000000000cdec64e03ed8b6900d7905edaa491c7b00d5cfea895d17a4000d751057de7ac55000d57a3c69fc625d200d704a3704dcc34d00d50cdb36754aebc00d563f24f5f5250100d335608a14f4a8a00d36be0544e29bab00cf6ddc6b227888200cdc12ad1784b12a00c75771b1108a491⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨156,81519,0xd5a32c8edd21ec400d3c53f7344eb9c800d54b4f26bd76f7500d35678a50a5fc0800d3dc24bf22904f200d1b83680edd037e00d32b269d386f45d00cfbc598ce45f5fd00d1135fd157a365600cba53223795e53200cb2c1918b3a64b600c388bdbcc097cb7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨385,85551,0xcf3037cc321347a00cf3801b46ac4c8700cf3d1f3ef46803700cbdb1e3d64f3df800cd0cf9d970f5b5900cd1ee07ca5e2cf500c565f94c36aab1f00c7a3371550fe6ef00c912ccb6c87affe00d5d22d4348a97c800d178fd5480f503c00d556a7c6d28738300d10d11aee2f588700d3bfba3759693a300cf409b6d734953d00d1ec7311f70493a00cd2a3c76dfee4d500cf6f34c05b8fe3a00c93ab2a05a71ac000c904be964ae244400bfaa212b09c1b4000cf30f688707e47000cf38c070a92fc7d00cf3dddfb32d302c00cbdcb1c471f626c00cd0dc39cf776d9200cd1faa402c63f2d00c56a48f4747f6ce00c7a55ee96fe8cc500c913e0a0d7f02e900d52698688c094ff00d179ca55bbf12de00d3b351393bcc63f00d10da5b51ce5c3b00d31d8dffadfc0b700cf415a29b1b453100d13c607e45e782a00cd2b063a666f70e00cddd6067b1fb7de00c93bc68a69e6dab00c73fa4dc064e0cd00bfaf3377538155b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨443,88271,0xcbac2ffc21947cc00cbb6319a49737750000000000000000000c955b7c84734d1800c97db876f2aec040000000000000000000c33d351d8855a2d00c52b0c72b4dcc2900d35d6f495a5f93f00cf171ac9224e0ff00d1f229f0794572f00cd821418c1b234a00d13bbc9538d304d00cbbd24355b1575c00cf557536d971fe700c9984196caaa17000cd04d054c526b8a00c59c1dc1a67a64500c53eb711e3a914a00bd1652405302b760000000000000000000cbadf4032c4ad9c00cbb7fa0a7a715490000000000000000000c9570517d467fa800c97f15f36d562cf0000000000000000000c33d3ea1ec1569c00c52b66316475b4f00d1ba9d79dbc3b0900cf1848e9298a69800d13d275d098160100cd83aecf0012aca00cf936abeeaf028400cbbeefa6d44538600cdb6cf130d7060800c999a956f47549400cb518457db9f5de00c59cab837d676d700c38dd87a9fa562c00bbf3c12cbebe2fe⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,89578,0xc92a79a7d190a85000000000000000000000000000000000000c5eec43c5473355000000000000000000000000000000000000c11bb1a231a834d00cfee868f2cedaa600cb88aed4244174000cf5b98cad90e15e00cb0bcb902c52c5c00cdb25162be083b900c92fd5f0db8a26d00cbce81306c1bd3800c70e6f73b66207400c956fe255c0d5c500c1d80d83e3a2ff000c19a8ab084e391b00b93c17a24ab4d41000000000000000000000000000000000000c92bd1efe94daa2000000000000000000000000000000000000c5efc8668faf99c000000000000000000000000000000000000c116569a624dd1e00cf3985473382b4500cb8af2a0de01d8400cdbb09745a2b2f400cb0d39f2776d36400cd15b31fc4e4f0300c93132a8cae403c00cb2962bcd0abdd600c70effd1c31077100c7bc149c4828d6b00c1d313450fa26a000c100f579d4d26e400b91827a3c0873da⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨497,90558,0xcf7a8ba98248f2800c91308fc65e1e1f00cf06da427e3015300c771a096f4852bb00cd4252b8ed61cd000c598d32aeed548300cb4bef0db967f4900c356418748dc6ec00c7c960d7a96334e00bde96663c04551600c1076a9b5f8b8b400b540486ebb23f19⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,91867,0xc1e1a8b7778051400c1f020312937ab000c1f9a0875ac2b9f00bf48358c63fdcd900bf789b361fa338c00bf942eac210eb7e00b7f3746db9b54ae00bb019f5fe32497000bb4d5f04e3f0f3300c9cccaac660fea200c56a2eef0a42a2500c93a6252db32c1c00c3dd45c2a439a7a00c77751acc3ce42200c3000cd4eb30a8b00c5735323e3bce1100bfa5ae5a68e6dc100c1df5cf215458cf00bb7bbaddf09ac3200bb20cf55387ea2b00b30cbae0d49893300c1e1a8b7778051400c1f020312937ab000c1f9a0875ac2b9f00bf48358c63fdcd900bf789b361fa338c00bf942eac210eb7e00b7f3746db9b54ae00bb019f5fe32497000bb4d5f04e3f0f3300c9cccaac660fea200c56a2eef0a42a2500c93a6252db32c1c00c3dd45c2a439a7a00c77751acc3ce42200c3000cd4eb30a8b00c5735323e3bce1100bfa5ae5a68e6dc100c1df5cf215458cf00bb7bbaddf09ac3200bb20cf55387ea2b00b30cbae0d498933⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨419,92709,0xbf334c47cea5b4600bf3ba06766d571a0000000000000000000bbbcf9897088bfd00bbf7926bc8efbc50000000000000000000b5a2fe2368f4e2d00b774b80fce6b6f600c724f38e42813db00c1cac210c6fc7a700c58c80e2af3fcd800c12c0f7d333d42800c3d7c73e4a1cc0200bf416c045ceae9200c1da810ac85c23f00bd0f43c0fea627400bf4c538de7bb96300b7fabfa08ac34cb00b79262a8180d5a300af50615666007c40000000000000000000bf334c47cea5b4600bf3ba06766d571a0000000000000000000bbbcf9897088bfd00bbf7926bc8efbc50000000000000000000b5a2fe2368f4e2d00b774b80fce6b6f600c724f38e42813db00c1cac210c6fc7a700c58c80e2af3fcd800c12c0f7d333d42800c3d7c73e4a1cc0200bf416c045ceae9200c1da810ac85c23f00bd0f43c0fea627400bf4c538de7bb96300b7fabfa08ac34cb00b79262a8180d5a300af50615666007c4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨485,92676,0xbb92e3c96ee66b5000000000000000000000000000000000000b93b3c1cb483f8b000000000000000000000000000000000000b36da843478426100c37213ee0113ee900bf21ce7e76c859c00c1f5f380081b06700bd7c6f7f47ccca500c12c8998959251500bb9b0a2ab8c735700bf31cbce71ccf4a00b95b969f56cb5e100bbb13e6a56cc6eb00b526a79db7e121800b3fada867c11aae00ab88e1c740854c0000000000000000000000000000000000000bb92e3c96ee66b5000000000000000000000000000000000000b93b3c1cb483f8b000000000000000000000000000000000000b36da843478426100c37213ee0113ee900bf21ce7e76c859c00c1f5f380081b06700bd7c6f7f47ccca500c12c8998959251500bb9b0a2ab8c735700bf31cbce71ccf4a00b95b969f56cb5e100bbb13e6a56cc6eb00b526a79db7e121800b3fada867c11aae00ab88e1c740854c0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨571,92540,0xbfd651f1a99e85200bb70873a4130b8b00bf3f334899123f300b9e3e9bb72437b500bd7d60fc9579f0f00b903fb3c860b90d00bb7ed7e8142a6e100b5a7cc101f2bf3b00b902ce7feaae35b00b133837b705a72700b1280de63e67bff00a799d6d5f592e17⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨351,97973,0xb5583fc39b1e01400b5628880e959a0300b569499c8e39b9600b1babe74a2d542600b1fb4af9050573e00b310093565275fe90ab3c9ee1e220fbc00ad443d4343f472100ada708db3f1d40500bdab874a44c509200b92682ee096648400bd115656738868300b76ba69c19df16900bb31cce706b1a6b00b56de3a427f08db00b91c0ad2cc9125100b31bb48f6e4c52500b55b1ae966b661400ade37f85b26636b00ad8610b07ca7e1600a534fc0ec16e2bf⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨327,99198,0xb1bcf163c592b6a00b1c8d3b2c9725270000000000000000000af2f5a79866cd2d00af56a161b05e2140000000000000000000a90d1866549f81c00a9d9cad335a99bc00bb1688e1cc8c2bc00b57a9279d0a973b00b96077c8cd3383c00b3cf2e73f0b6a2500b7889e044da8d9a00b1d1187e8d5694a00b57247ebc6d8f0d00af70bcaa3d72ecf00b1e76f96b6c46ff00ab4330fcf276b2500ab138ab21c9d20100a19c5e614761dc6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨386,99481,0xaf27ec584fee2b6000000000000000000000000000000000000abb1f1d80265ab6000000000000000000000000000000000000a5dd327de94300300b76aa744eb5063600b1e871be549d4c800b5ca6b15a86726100b12ae9edec0617b00b50023f16b8811e00af2dc9e53c9565e00b1e6e2d34cc151c00abdd937e153874800af42aed34fd974900a77b7080d0c901400a76bade2fd5d3e2009dea31ee79c96b3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨460,99791,0xb3de576765d51d200af3ebcf42c2d1a900b32d2d053df5b2700ad8473f2ff53ae500b14e4f4b2b768c400ab845f2e9394af900af382499260fbe100a9273fed9bc666000ab89fa2b9032bdf00a3966555231e78600a3b56e5667c4ede009b08f84a4e05ea9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨334,100884,0xa7cb47980c6a87600a7d905c9d55d22200a7e20c701b0bd5b00a52130be1d7a97c00a54af0c7a079a9b00a562baad73d8b85909da066729c31b7c009fa34c2c57d8c9c00a1108cd5468076a00b13cbac4fbfda7500ab9f98a67756dd300af898e9435a0e0c00a9f2bec0e5a570000adac2ae10de24e600a7e832aafe40a4000ab83a0bb0c3698100a571d31bb8f9f3100a7d0c5071f933ef00a1370bd9154da0900a1092a266e9390f009794fa65d51890a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨306,101710,0xa52a3352769d3db00a53221dc89a55970000000000000000000a18fee6e4c253b300a1c2f7653470d1d00000000000000000009b65a64527f77c9009d3614a345f6e2700ad99e275aae5ff700a909dc4b901db4d00abfa232e7d211b200a73d7d410557b2800ab1358f11341b7800a537a6b6eeb889300a7fc6a6b430b60d00a1e4e1a7998f29100a54936844f88c1e009da492488aa9ba9009d7a398d17b382d00951074dcb777f65⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨363,101752,0xa18f7e843f09a010000000000000000000000000000000000009f209566c87b4ec000000000000000000000000000000000000993f4b65f67ab1000ab0aeeceec9f99800a557a934f518aae00a94a0f3b4dbbc5a00a39b93714d0d14200a76935663ccf25b00a19757d9c03259900a550e06a576b616009f3d13a75af17ab00a1b82885d5b5f740099f518f79020cbd0099f7614a14e89890091486779d493fb3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,101914,0xa76189aa8b78ef400a1c2e497d05b35800a5b4245e66b2c4100a10d452dbb3270600a3dae5994301ea0009f08644dff0ff2d00a1b3e9380ca8a3a009b8c7e4c9b03d24009f0fec90160c3970097118747cccc515009732308158a4db5008d4d9530e1937ae⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102579,0x9b3e9f529abbb42009b4794478c8e6f3009b4d8e7bccb684c009795164de0f4a620097cb2a06752c5720097e9bc2ab312aa30091225cfec3f66ae00932ec717f52a5fa00937dbc70c40c58e00a3cf7a07e968c01009f26c99aacd7f6900a31b5e7385086dd009d5c42432488bb800a1302f40a7b5cfc009b5183d52a4b6e2009f10868ac0aae710097fcf2842a2f65f009b46d542ebf06ca0093afd0a9b1a585400936546ce81079f90089fe1f89a9fd4ad⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102811,0x97a24dbde54ebe20097ace5b1a2802030000000000000000000951c36a50f0744c00953e15d21a6985c00000000000000000008f01274b274f342008fc538e7c4e5b8900a12849ef9de2414009b788b4ebb1a427009f6a43dd116dbf80099bd826be776244009d878d9b28b93b70097b426cb78bc8fa009b6835fdb7a76970095543cc255f038a0097d4b2781b0c7e200912be89c1dd6d5f0091014929aea5c7e00875fe19a1784434⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102256,0x950eb0a17681e630000000000000000000000000000000000009184bc0f66cbd360000000000000000000000000000000000008b75cc8ecdc92a0009d71bc5961dd3520097d62cd27310ba1009bc6515e11e1932009717df2ca3faf490099eebe2f91d73af009513eab7a4a42890097cb209d61b58730091ab0fb03f8b5b1009528ec40372dee0008d441e2207e1365008bd5f43bfd95bd5007fa17b453b12909⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102220,0x99be7058e6018c800951b9342c35ff40009911b0b86e2d1a80093505dfefb7b74900972716c93f9e7e20091457c820ceb233009509a7de0c37d2b008dd50f2793b1404009136843f9eda6a30087d9264943d3051008525293f0b0ace800793b7f119bf45e9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103576,0x8d43c086ef441a3008d52cd14f8c3a70008d5b526934f815c008948d3fe97c2458008998bc4c2ee67710089c01351b3795a6007f3a4900f3a39ac00836af4d48a2a1790083eeda02d1820b00097070a5cbe7646200914c50e6ca4adbb00953c3d7e10bfe3f008f8092df7b9ec43009347df6b5738cb2008d6120b96d41d360091121f2de2317e40089d8edb49466c7e008d0f78a7ccdc73c00851e69e27a62a6c007d24b013cbe4b1900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105598,0x89587edbe5a04f8008966a8587a5d8cb000000000000000000085605c62f14d9bb0085b184c84df17e5000000000000000000079d97740a0a022b007f7644eeb8d610f00932402f012e6458008d6df2704e65b41009157c7450573674008b9dd622ac6623b008f5bb58d6d3869500897011916488750008d1e9f87b29d2bb0085e39b849ed86f200892c6464109d434008127cab7ca69b8a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,106936,0x856e59b7132c5900000000000000000000000000000000000008190de2d137e98c00000000000000000000000000000000000075e83921cf91435008f36bbd9400e2760089835899031f985008d693cbcce086600087b051a60cae33d008b687350dd917fe00857a1ab04d78c8f008925a0723a877290081de45341bad85d0085304e21c0ff62e007bbf6e2943dcb900000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108068,0x8b413ec7583712500858ea9423664a65008970aa78c69c3360083b63171d935cdc008767b6b9451730f0081729ae5c4fec110085173292321a911007d9e9901d722fa5007ff4f934ef8f3d6007323d46d9323df80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2097665727333890528604343320309582500198697099909485412623436737

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N73
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
