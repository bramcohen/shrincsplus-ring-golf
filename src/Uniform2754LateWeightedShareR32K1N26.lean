import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K1N26

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,26,32⟩
def factors := Factors.ofNum 5492 10585 6209

private def p32 : Recipe := ⟨0,65537,0xd19f8c5054b48d300d14c704043c3a4300d39f8c5054b48d300d34c704043c3a4300d59f8c5054b48d300d54c704043c3a4300d79f8c5054b48d300d74c704043c3a4300d99f8c5054b48d300d94c704043c3a4300db9f8c5054b48d300d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨680,65538,0xd7d5ba90eb46e2000d7d733010babe6200d7d82a3cdfef5a700d9042fd670a682c00d90a101f1445d4900d90d693de3f0c2600d7245bdcdf772c800d78329631e1246200d7b69db2ee4e4f000db379e6ebec07bd00d72c84f5a2e645c00db8f79d2d8fd80800d77faea588668b300dbf34816205913500d7d8d2ad2c8ed3000dd29e4cb3be8c3000d90f8923bcfcbff00dd3bd7df3fe8d4100d7d61b436ce8fe500db9ccf5dc66a74100cf7bb8e7460686000d7d76fc1db125d100d7d8e831fb7761300d7d9df6dcfbad5700d9053e37e8b39b000d90b1e808c52ecd00d90e779f5bfddac00d726be493a7ba7700d7858bcf7916c1100d7b9001f4952c9f00d9b81021408008d00d72d812ebd8ba1600db1a51a7f77555f00d780ff7d08c023400db613f0acb11dfb00d7da87de1c5a4e100dba5f6fd2f1a87900d91097853509d8400dbbcfec21aef39400d7d87dafc7ed79400db0c8f1276b0ea900cf9e57d99905e72⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨835,65538,0xd7b93137a9437c700d7bc0c50c53148e0000000000000000000d74c902ca96190300d758f3e697c874b0000000000000000000d318fca54e290ff00d3cc218ae7bc0e300dd074702fb5d7d100d7dbe96380427f500dd0cd93df7fface00d7e0c437b6d48fd00dd03408128b42ff00d7bdfffbdbc358000dbc316059e5e7c700d760ec21242c8d000db2972840b6005800d52795a8871fc4000d39e9ede737833c00cb44f031fc3fea80000000000000000000d7bce9c72436fcd00d7bfc7674a99b7c0000000000000000000d74fec89301b61900d75c5b19b7cf8c20000000000000000000d3213dbb0b4ac5400d3d51ea5f416f7500db78f1449872ffc00d7df5e4e84996c200db81c300d6e3dc100d7e4761824a6b2700db74ddfabf5748f00d7c1bccb344475600db4578ee294536a00d7645a34ed663cc00d9ad17ec14af4c200d52c4dbf0b8212000d31c1b388c6a68300cb1f58f7022afbe⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨404,72373,0xd5e002623ef67e5000000000000000000000000000000000000d513c4c2a806822000000000000000000000000000000000000cf7713f45eae12d00dbb33cdfaf7238800d7771432f8e421700db7d6c34361528a00d74250c71743d4a00db31d696f86267f00d5e40d504eab1da00d9a77385e752d8400d520ace86f29b3500d7987823f668ea100d13b15d768d6d5200cf7fb5d34c15ce600c5bd3f4cf0026b9000000000000000000000000000000000000d5e6b341ca5ebf8000000000000000000000000000000000000d5180b46f68568a000000000000000000000000000000000000cf7c647f9b2172c00db3a867b983c20200d77ba2993147e3c00db14ab0047be47100d7467485c217d7c00d9bd3ba46e5b69900d5eac631528b22200d935d8a0e8cb84300d5250d333cef25900d72be56d7b61d2b00d13eef59cf6b2e500cf0de218593c59b00c5afe9864e685f2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨569,79873,0xd9541d1d2ed269e00d58a7519e9637b500d90d48a70c6ffd100d52ebcd60ba237700d77cfe8f70618dd00d386c9bf2d0f26900d5c50f06a73efb500d17cd15ade8638d00d35de1aeaee79fd00cd08b8cf4a36aaa00c9b3deef98e604c00c149b117d8a70a3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨636,85810,0xcfe1fc49455d61200cfefd05e87b8c2d00cff8e5650104b2b00cd4567b4cb14d4a00cd7b414e8e4cc3e00cd99f0276e4e0a832c3f4013d4362f2800c7a4cc466bf32ae00c9245873d548a8f00d78745c8f200f1700d33c2a3b66ecbb800d71d1b49dc959ab00d1bdb4b4a4a9ad000d56b7d2c40e983200cfff156b302ef9400d378810577d28f000cdad688ef1d410900cfd60abea4755cb00c9567f5b160981100c5f09ab1f4d58e600bd723d710f00b0700cfe34f1ab4e737f00cff1232ff74299a00cffa3836708e89800cd46be4524f078500cd7c97dee82867700cd9b46b7c829ae332c5033667df9b5f700c7a7b904c81c6d100c925ced3035d4a000d71e1cd610a606b00d33cdc8f3e3555600d5a364320f71cf500d1bebb7a622bbba00d50cb4c7550fd6700d100341e4fdc68000d31911675e79ad900cdaebf1f4bafb4300cf66b9bc26c1f3500c957f5ba441e22200c573ef69dc792b700bd75f4bc37ab6b0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨711,90189,0xcd22b3d6ecc93bc00cd2ae9c35841bce0000000000000000000c983de56924f6c700c9c1e0de2d333a40000000000000000000c165c48bbb1624e00c3ef5dd94871b7f00d50ba789592d5ff00cfa8075da3031f500d372a5f80edc33100cf1b39fa901a53b00d1bec49c980572400cd309f6ed9b809700cfbb2afd27a733200c9eb337f751cdc000cd1ceb3484a320d00c57bcdc36bf3b6c00c31c933500a6d0d00b997c6ec328431f0000000000000000000cd245b6e1ca195c00cd2c95456e173df0000000000000000000c986d3d6b6f98c800c9c4f1d4fa711ce0000000000000000000c1721b2dba8153600c3f5600b2f94c2500d388d05eaa5aebc00cfaa0879c3066af00d311a8fdca3a99300cf1ca2a4cfee2a800d14b5dc765ac03600cd324d9c342680500cf4b5699e2f32f000c9ee55e3a9b8cd200cbafc52f6fc724b00c57f156eeaf2f4500c1ad057a61e0b9700b99bab4f24f1bee⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨756,92658,0xc957d5209e549f6000000000000000000000000000000000000c5dde73673aafae000000000000000000000000000000000000bf16d7400a3a95100d14b4b9bf9b44da00cd038a1d88bdb5c00cfbeb7aad5ab63200cb515955a555c2c00cf05c81752089fa00c95fac93c0147f600cbfa157c0dd265d00c70f13de8dfd20100c93b61a867c80dd00c14ed2305e18f8b00bf32884cfb7f48f00b5663f2bac195f6000000000000000000000000000000000000c95ae0740210245000000000000000000000000000000000000c5e336ec9b69f14000000000000000000000000000000000000bf205e7f6c4094800cfe72584bf4852600cd057fea452f02c00cf4a788d3abd38400cb54079ba0dd83300cd84f6b9012449e00c962c021fa948d300cb7ac4fe6cc982800c711d8da232ea7200c7ddd1cdbcd913100c1541378e10e33000bdd0e9a465bdeb300b56c2e05f783d46⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨822,94269,0xcd1daed3d40663600c9311c3b1af0ae000cb7c5a467f99cf400c784692f31c836c00c9b3ab7cac43dd800c586c2ec9e43ddd00c7950a0df11668000c312eeb02d553d200c3c9ef77e18bb7400bbb22d543c38b1c00b9a56163cf530df00afcf2de4a3421a1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨626,96189,0xc171f538e11eda000c17fc91055b4b8700c188ddee37b72f400bd81c071379ead900bdcf818a8fce17300bdfbcf31f28da0b32b3f07b73758eb9400b769aed64da9aea00b7f015e6244f62a00c9b6182f5d66a5700c551e67e525da1900c91a96e8b65297000c3a149cf059daab00c7353fb1b6fac5c00c18f0dd8bf5dd0a00c509ba0f655728600bf0bf619d9695ef00bff237db0c0c53f00b9212ba752b595200b5c41139082703c00ad2caa05092ba5c00c1776ac9845228300c1853ea0f8e806800c18e537edaea7d500bd8aa6a0113eab000bdd867b9696e14b00bf025ab06616cf132b51f790cedbfe7400b77618746a64de000b7fc7f84410a92100cd138c0e2a7b03b00c555c24e1e8029300cb637aa56c9994600c3a6445ede6c61000c98503c785b524800c194836962911ec00c74e44552df2cb500bf10693146395db00c3395ce9a1fff1000b927607661132ce00b91c55e52304aa000ad3a35b086d8c6a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨832,97932,0xbd785bce74803b000bd86305c33721410000000000000000000b9920ca3b460c4a00b9e4d7ddf76a2dd0000000000000000000b15f658e4f7dfe800b3b52edd2e28f2d00c5cbf59a6174a1b00c1601486f31ddda00c5236b830909ae000bfaab6dcbc6356900c3396bd4588cf7500bd8fd7cc77815c800c10dd38866df2bd00bb0e1d8bc8d854000bd19cc02d4105de00b54880e03c50db100b1ff0685c338d8200a9591f3bd4179180000000000000000000bd8457958c49b0d00bd924c74da27c6d0000000000000000000b9a58b955f758ec00b9f90d743fb77d30000000000000000032b1dc9809169b6fa00b3d9cca59cceb5300c9214ca5edb3df600c168c1ce62640b200c76e96562d7675100bfb5f41789b784600c58a436c760413700bd9c09e9d67f52f00c3536c802da7ec100bb187249f60c49800bf627b69eed336900b55bfb45a7ff09500b5416b1639ddccc00a99d5af20085b81⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨976,98658,0xb988de0b2470532000000000000000000000000000000000000b5d05134944a360000000000000000000000000000000000000af0d9d0487d790700c1d520a03e2d0ee00bd65f71a1210a5f00c1277baacffc08f00bbafb0bd9eadbd300bf3d2cb4255c38100b9944a73b3bfeb900bd13a86e962b2af00b7101b33acbd97b00b92c8793a6f3d3e00b12ae16dc2e438800af13ecec8814c4200a53ac5f9fedde10000000000000000000000000000000000000b99d7424edb3c0d000000000000000000000000000000000000b5f352ce4594401000000000000000000000000000000000000af69eaadaf25b9500c52710d9499b4ef00bd748b97d4e595e00c373b2c8b6f183200bbc2b9c32be078b00c18efc23fc9f29600b9a91db933853bc00bf5ac2785c56fd700b7225c84e3b05ce00bb7a0bebf49be8200b150465e37e9f5600b15b18a0ea8e5f500a594e2dff1c1ac8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1238,98884,0xc12a822164daff300b97fd8bc393625600bf77198d12d876100b7d031909619d7800bd90cc8dddc7bf300b5b44465d1fbc8c00bb5732d4ae3782000b31d8d558053c0900b76341135d27a9d00ad0fbb0def072f900ad3a093f2cb90e600a14a26549161def⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨729,123316,0xb3b0cce5c15099600b3c3682e590cd8d00b3cfa091c785c3d00af6ac0a71597e0d00afb35878aacb84c00afdcb54717cb8ac32a59ef1782182a9300a92b0a768465f7000a99bd3556d8d21300bf2dfa504ae086f00b950e18ce51684100bd30062e73db12600b7431d6dde0b91f00bb00d4259179f3300b3d7f3eb658ed5600b758cbab7db9d7e00aff6f48df4fbe4500b30e5453a36e91b00a9e0d9c55974bab00a7a56551571b4ea009d85385939aeb7d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨283,120005,0xafa41f40318f83500afb53a8f661ac4b0000000000000000000ab7a34506d658ba00abc7b61f1f4c6b40000000000000000000a312c566fd7ad0600a55e57bf4f8157100bb0d68e5c6ac34200b52b01e14b54dbc00b916b8762ccd73300b32749e9c9ed61f00b5e809a3bdd6ad100afc131ed402638e00b35adcebb194deb00abfb8e17743d05d00af34ec11661fed800a70afbc4a11e7b400a3ba67e435aec1a0099a618c12f00f38⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨316,117930,0xabaf916129ba080000000000000000000000000000000000000a7b2020d684135e0000000000000000000000000000000000009f94adb71bd0fc000b5fa3245b7f78c000b11927403af977700b50aef9213d4bea00af1bca7032a0d6f00b1dff3e85f6879a00abbcfb7cadd5a9300af6051bbbf6ec2a00a7fce5047b871b800ab47785410c533700a1d483293aab305009fd1b74cdb96c090095718d41d82a871⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨353,116884,0xb1f1a49863b385700ad136393fb77c0b00b10897c53eed45200ab1848193d0b66600adde95c8b81d27800a7b85eb8c3d0ec600ab5b822f4baebd600a3da6260b6b221200a72f007cadd7bd6009d27eb70b64d83f009b9d1961bebc591008fcb68c24d122bd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,117518,0xa3839e16756692400a39333533b05fff00a39d6f57963559b009f43a297a3c67c5009f86b74c9c605e6009facf012c905e54329539b3274815d870097e338d6ff484d900994d370d8a3573300adf2523944c211b00a910d251814dae000ad0672a7d78bd6200a712162d8768e4700a9d097815c6da3200a3a468579935af100a74169359d297df009fc53123e22368e00a1e5793aa9943520099854709129dd8a00974314dcc14f0c6008d2f66049b31cdc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨249,118503,0x9f7bdacd68cbef9009f8ac35717ee33700000000000000000009b48542c0056815009b8f05d46538021000000000000000000091beffc8e87bbee00951e4d365cecb3100a9e9e451396355400a5094bb782bbeff00a9002251b96021c00a308c66f328337700a5c431601b0d5df009f952e54c1ef01500a33ec6d73af8629009bbe574f46a0ada009f0e9e37cfdc5480095b333bffd081e2009376e1dafe2e43d008956033c2116431⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨280,118756,0x9b829dcd4cc88af00000000000000000000000000000000000097739ca3d0984460000000000000000000000000000000000008f4f494da4c8dd400a5e0e59fb969e4900a102a547c1c874700a3f6b2e37f0c6a4009f0278205cb280000a1be03dda615999009b8e85f1a16965c009f3f6d5d826ac590097b711d67bb7870009b1c680c5316abd009181a6d9574184d008f900cc80fd0d7f008530e3fa7df7a75⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨312,118883,0xa1dd2e2a8d1ebb6009bfda7115d8eada009ff231307b2df580099fca9b505c16a1009db8bfb55f01f8e009785b0b289d7756009b3729c15ea2a00009394a0fa33740cd009706b8123a1a0dc008beeb47df69db8f008b66b943cfd500d007f83c94ea6d90a5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨257,119944,0x93539ebd3daa4e900936168e0857c93b00936a775ede89a4f008f14e96c250288a008f4e20fb61d76b9008f6ebaf627bf4c832850ecd2380cc92800879832e163186fb008918ab4a342e854009ddaf7911fb85a70097f5a207c2c1a31009be9d15ced76be20095ecfc230e45f5b0099a780fe157b739009370a2f1d86634700971da47370dd8ca008f836b055a965d00091a64e771e5a79900894787c8f49ee3400871dc33af7fc882007d060fe3305645e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨204,120910,0x8f4bd6a50fa041b008f58f3e5b09bc2800000000000000000008b19e3296eeaaa5008b56416c800a67400000000000000000328186964e78c958c0083e7ff4b0fae1bb0099ce5ed3f7df2be0093e3aadc5fa01be0097d9cbe1607765f0091d8de735d2fb7e0095998c1b78c27ba008f621e4a959ab6200931adbf3bb9ebd2008b7ea8f4e1e5cd7008dd82b7f6b1f587008570dd71abde29800834ecceb0e20196007929b965c11f554⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨238,120960,0x8b51d3e45496ba5000000000000000000000000000000000000874040a2b79ccb80000000000000000000000000000000000007f261d191d730ec0095c269f08943018008fd4c935185672d0093ce5264ec980d9008dcbf90470310a2009192cde6b4464f1008b5c43eca84347f008f1b9f3f2036967008779ef2da2f18f70089f2484d4766ac400814a96e8a5a10fe007f66a46b4d28c5100750bb5ac845790b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,120870,0x91bce21ef33bbdb008bcc8e45c03b1f4008fc8f5bdd60fde30089c447c31260867008d8df13152412ca008755404e9b475e6008b14ff4e843aeef00835e61fdbfde52f0085cf629d2a4dca4007bb2bb31f0f377b007b392792c27bb8d006f5b3fea06e7735⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121501,0x832ea9787951b0800833a38fef2ba749008341f008c6e5f79007df8151786401df007f2bd44c4c2d93f007f46d84a78d21a90075186ac64d089e5007786aee511d0fbd0079021671d9ad64e008db6bc596a325890087c533102841f0e008bbed6157d6f8ae0085b7f0453b241e300897e923e7a6b5180083470bf771034e2008700560b80e8238007f57d2a7fae85e000817f09eb6fa9d51007929e253b36e3f00075f750df5554a11006bdd905ede93754⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121818,0x7f2487abbf36859007f2fc6621d86dde000000000000000000079f5c3a6a875858007b2eab13ddf213300000000000000000007116e3af14b1a070073a9373677907ab0089a136159a045680083adcb630aae9610087a80ccddcdb0570081a0eeb224113e400856c92dc2a899d0007f3787b2a3c1fe10081f5e04cf0ff20d007b50be2485e7071007da38d31662cc9e007540e7bce70037a00715f0cfb9ca04db00615eb560e56edaf⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121473,0x7b207957b2d9327000000000000000000000000000000000000770cc40082a50300000000000000000000000000000000000006d1d75db5eafd1e0085889d105a4eef7007f946cf1b420f530083909b1f421fa40007d8a7a855e3fbd300815b426d9f5b388007b2953bf8d26e36007de557c04b114d500773e8f93abe9e250079a0b698a17663d006ff419be6e04a0d00673c1db7eed2a8d0057ede30bf2eb73b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121302,0x81738824eb78077007b7eeef2bb11201007f7b23b40dfcd7d00797531492bb36f3007d46fc32dd894a5007715d7f2e180f310079bd7b000e97cf200730fbe1954a0ac1007559c74e3b4514d00694c574c9193868005d0f9e18c90573c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,122547,0x71ae524974d958b0071c8039136dc0bb0071d68fa50a45207006d165c995ed7cfa006d72f2b7d45d068006da087b7357ad89005f9aa788ba6858e0063f62b2ea162efc006557ba4f0053cd8007d5b02fb87895cd00776413ca04cecb7007b5c756decabca000755394cbfdd6eea00792168494416a340071e07927cf86bd700756abd67b43f7d8006dbd53a04cce9ea006fa837877358b9500658e7f7adb7f5920000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124582,0x6d70091336e2f45006d8504d1e60327a000000000000000000067bff5c9cc2e5030069356eb2a9e6f1600000000000000000005b35528400308c2006102e90b372dcf6007935437ceba337800733b105bb6797bb007730f5f18c78a3a0071265abc04c9d560073ef11921d83acf006d92e8afbea446e00713242d2335fde100696a0bf143ef844006b88dd8fcdc90cf00619aeb2d017f9030000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126126,0x693e3b8a171bffe00000000000000000000000000000000000063a93bce911dc3e000000000000000000000000000000000000573ef6a939c3ec9007509c8f8c57a0df006f0d4d72bf275d6007302cbf6b516133006bf066b8782e15b006f9e3df4e01214b00694d1d8c5522f76006bfd0fb53b5413700651e5924ea8991100675c6fd29d2ff8b005d3585775af0d6a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127333,0x6fbd38c8f2574a20069c135989d816c1006dacd79edd818bb006798d74b80ceedc006b518bf65bf1c1700650b20683ec86920067926817beb72f1005f91bc9be49a4b70063077ca038e851500537d5045ced19880000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling25 : ℕ := 37088536666262751804559140281539276075481589931952075746030
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 40818269343663336633464413210316442296274668723415962726007
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

#print axioms bound25
end Fast.ShareR32K1N26
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
