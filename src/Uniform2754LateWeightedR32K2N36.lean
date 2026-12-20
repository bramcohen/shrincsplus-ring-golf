import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,36,32⟩
def factors := Factors.ofNum 5006 8772 5606

private def p32 : Recipe := ⟨0,65537,0xd1585f7b493858300d1137f95d42d13600d3585f7b493858300d3137f95d42d13600d5585f7b493858300d5137f95d42d13600d7585f7b493858300d7137f95d42d13600d9585f7b493858300d9137f95d42d13600db585f7b493858300d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨337,65538,0xd796059a33ed47f00d7973d9062bff7a00d7980a73954e1ca00d7cca3bacdec8c400d7d660fd4a6935100d7dbed9d6296eab00d727c8950f9d69600d77659384309c0600d7a0fd6061b007100db0859efdc797a900d5fe6215fd6c47c00db54d138b0d473100d747e5fc9702a6700dbae0e26016432b00d798960a3b974e200dd050800e9f489700d7df7317bb68ca000dd1f5023b94ae9200d7bb1627bea2a9800dba50a0f3b508d900cffacd9b09315b800d796873eb41f57900d797bf34e2f207400d7988c1815802c400d7cd451f3d6fd9800d7d70261b9ec82500d7dc8f01d21a38000d72883b6ad57c5000d7771459e0c41c100d7a1b881ff6a62b00d9354bab09432c600d5fef95f1ba8e5e00d98f0f06ff20dad00d7484a2acde4b9900d9f7fa6c1c3d1cd00d79917aebbc95dd00db321531d03448000d7e0147c2aec17300db4ef7f76823a6500d7bbd1495c5d05200d9c6bb8eadc246800d10335fac34c15b⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨470,65538,0xd796cccd0ac5c6300d7994376c0fcaf60000000000000000000d73ca3dfe97843300d7477f2c4c913480000000000000000000d33bf56ab1bbc9400d3e0e5d9a1e9e3f00dbd5c3b5c9c309100d7a9caafab1016f00dbe4f7c073e19c400d7b343378f0ac5a00dbdaacaf2326cb700d79af26fbb4123900dba5ee165d9b0c300d74e79a8e515aca00db21096c44d40de00d52bc9dba8eefeb00d5208900f7c1c0f00cd06d82d308c0d60000000000000000000d797cc5c398f3a800d79a43c5ce991c00000000000000000000d73d4a050f1ed3600d748288d89289de0000000000000000000d33ac91d350e10900d3dff32fe3b17e400db16853a480dc4600d7aad65b34d4c1300db201ca421bbff900d7b4587c7eb0cf600db1a9b599bf611100d79bf3418130fd900d9f7f87e04b6c6d00d74f25179b8687600d95902a5bc876fc00d52b622a1b80bac00d347f82dfd4f31b00cb979328b23dafd⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨280,71692,0xd5d472ce6d25d51000000000000000000000000000000000000d51783d8169639d000000000000000000000000000000000000cfd0e1346752f6800db9995a2d8f495a00d76227141f6ded800db6b1752cd5cd5c00d7343337dcd465900db27de4551e916c00d5d8246e77228be00d9a3d36808dec3800d523776ec6f4e1800d7a9da1bed1004400d16344d63ba2b4b00d1322ff741c7b7600c77af58627e43ea000000000000000000000000000000000000d5d4be3ee6cf70a000000000000000000000000000000000000d51644851d54315000000000000000000000000000000000000cfb998996f2a02700d9ea40bd10b658b00d7632c59d12ce8800d9b424fb9d4eec700d734e378ef79a6900d964918b772ef8500d5d872086aae17c00d7fc6aaa910402e00d5223d7ef7a509a00d7027d2f40fd27c00d157a4befb3618400cf62f95c968f41600c748c0739a90a46⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨390,79105,0xd915e25abeceafe00d5806a2d71f8f3e00d7bdddd927b9bdd00d52aa7d6c58604300d741b2c2642acf100d38967d8af7958500d58ae9d8732161600d18df5e560d1d4800d3468ad48c63aa300cd3fa4495af3c3300cb2df70679fb70300c3133cf2b2133bd⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨460,84887,0xd10057a1389798d00d1074d8702a50e500d10bdfd3a73e3b400cd714d943394fa000cda993bf1c344e400cdc9a42f2d96f2146c5691e8b30d71bd00c90ab0698638b8900c96da2f00fceeb300d78cb818747480400d341df4781ccf2c00d724d9d51416d9500d1cc864e2ff28b600d57cd739fb31f8f00d10efd24d6f07e000d397af6f723191200cdddfcf6ed0038e00d112b9ff658c2b100c9aa316e20a538f00c78bad793c5df9300bf2aa1dde0f5da200d1008fd32e8f7e500d10785b8f89cf3d00d10c18059d3620d00cd71c244c51f7df00cdaa086fadbed2100cdca18dfbf2175f46c56c92a9910ac5700c90b3d3f67b7e3100c96e2fc5f14e15a00d5e071ccf1fdf5a00d34219f22d5934200d5649eb44b5ad7500d1ccdcbf5e6a2f100d3d1f49ae45c2a400d10f3556cce863700d1f736aff51c06900cdde71a77e8abcc00cf5928695c3b4e400c9aabe44022463800c5e781e5d2ed37600bf2c1c89366e069⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨564,89025,0xcd472d5a9c966de00cd4fc2ab65c72120000000000000000000c9d3b4ec5eea62b00cb0b6d2e86964090000000000000000000c30d98466cf685900c548638d918adfb00d51c99c341e78a800cfc52b6fef7d18000d39047b5e51168d00cf34209c1085b9800d1ede87bcc8181700cd55b9872a83a2f00cffbb9da99d495500cb21c310d1ecb5d00cd5c18f9f518c0500c5ea4d5b096f79700c3c94e33134017800bb4f443edea24e90000000000000000000cd47a7988d6c92c00cd503e36033ae7f0000000000000000000c9d455c93f7fb1400cb0bc24a69d728d0000000000000000000c30d946987a20e000c5485a56ab03c0700d359d23c139958100cfc5d40e626678800d1e9361223c435400cf3492db0b05e0600d12f1521c726e1a00cd5635f46e0c7d200cf39cef8f42004000cb221b2490e350c00cbb2fad6108a50100c5ea5eb09dba6d900c31e16371cb45c500bb4c5c84156e2d7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨603,91334,0xc99802ee57f4925000000000000000000000000000000000000c72d4cdb60c5810000000000000000000000000000000000000bfb0b88ce4a7bef00d172f993c4965c100cd244d5781f271700cffcb650b228a6800cb834402b74d0df00cf3171a16ca335e00c9a09362c7a209400cd3189ae37d9c6000c7514d073642c8400c99295bc99ff6a100c1cc3219b35470000bffdf8a146a92b500b73cb539322b081000000000000000000000000000000000000c998aab0dad5a04000000000000000000000000000000000000c72d8c48ff933f0000000000000000000000000000000000000bfae6ecde0c435c00cfc397832f9811b00cd24e379cce0b7b00cf3772509e06a6700cb83fe152fb225200cd777a74762ed1100c9a13d9679b286a00cb7a2af7fa85e8f00c75193e80af509d00c7f76f5d635745300c1cb04a55de023400bf4103c59a0586a00b734f330f89de1a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨653,92922,0xcd1711825bcbc4000c96715fe50a9f9f00cb79b43b7de56e900c7d170f693d773200c9bb0070316e05b00c5e22b281e487fa00c7a9ec72c387ee900c3649ff40f6801c00c3fe85f396be41100bd4b68e7f88a0c700bb37312fadb24d300b1bbf8ed71932ee⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨463,94880,0xc1e213c943d596700c1f323ab77935a900c1fe585eed7c60a00bf0cafa7f05774b00bf3f1d789eb24b100bf5bd94ec70497046b5b3831e8c5be7a00b91fd5c68a1580100b9866ce0f99eba700cb0d3af3708d72a00c5a1a37f945eb7700c960e68214c96d500c5069dede5e4a3e00c78b65582f425d900c302fd6617d060500c560362a4db5b0500bf6e150ece16cd900c165e60c39aa58000b9c5361dd8732ea00b7a7a206da8222600af2997ddee0b55f00c1ea529e662057900c1fb628099de1bb00c3034b9a07e390f00bf139da0b3c314000bf460b71621dea600bf62c7478a7036746b5f838bdfd3403f00b92acc15a4d6eed00b9916330146029400cd3edb412fdc85100c5a760b3ebb598a00cba1f2ff2efe4e000c50a54d95a08f7e00c9d44716607869200c3071cd0a8f5c0c00c7a1222639e89dd00bf75030791826ce00c3a7de639a8b6e000b9d02c6cf3349d600b9f5b8347de8fef00af409e3f8a9c3ba⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨765,96556,0xbf02a421de9afd300bf0b7839d1b80ab0000000000000000000bb2af4a1534f15c00bb6222dda3099290000000000000000000b3435766c5e13dc00b56b62906e43b0700c728dd4ee37227300c1c9232359c884400c57e7ec4f1c404000c11a672b12e194400c3a5dfa9baf29da00bf11a096754c83b00c179700ab7ada6b00bb86fffea638d3400bda91d8bf58e32d00b70ab2851ec2d9600b3f692080603da300ab632c394d82ffd0000000000000000000bf0c36ab7feb02b00bf15232b7e64fe70000000000000000000bb3b57ddfaf259b00bb731452a75be1c0000000000000000000b3a7b75d1a0a20600b58e23478632ac000c95f9599ddfec1b00c1d68a5d9fbfaa000c7c4ffc2df1455600c1232b58d1513d800c5f3a2d3d41836000bf1b5c28e22d8bc00c3bf0261b168f8f00bb984bb31b7119900bff779ae31e158b00b71d1b6282c76cb00b7299a89704fd8000abb4fcc26e29889⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨877,97160,0xbb1cfe30208aaf4000000000000000000000000000000000000b76b13a67120fb8000000000000000000000000000000000000b100bd9c561191200c33ebff27732fb000bde98a81cf91cc900c198d5c3b089be600bd2d63c009bb5f800bfc2df522ba3ef400bb24932894b015d00bd97b07a4fe6bcb00b7a1e707131787c00b9dbb2c6244006500b301673e731db5d00b11c09b3947231b00a758477de6edf27000000000000000000000000000000000000bb2e761847dacad000000000000000000000000000000000000b78a7458dc7d07f000000000000000000000000000000000000b1525ebfd64697200c57980f3f88bb0800bf0094e010f76da00c3e431aab2a422400bd3d0d5464c293200c30afd6e10879b800bb363b5e585eb0100bfe2d651db8114c00b7c28341c61e6fc00bd19b0e5050749d00b3263dbb87ae02800b35064bd5e5efe300a7c8900dc8927f5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1060,97289,0xc19336661b5619d00bb182aa23db417800c102311a777e0d000b95a89e6aa3d0b700bf1bbbd6c2d37f600b75293eeb2ba83100bbfa0e44eff91dc00b3dac872e2cd17200b9188fbd2dfb30e00af0779d7d338ffa00af443b88fa015b700a39b2b427a3cf84⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨626,113546,0xb51a67463b7f2ec00b52556db920d6a100b52c858b417f4bf00b11307359fbf6b200b1452b60dd96dbc00b161bd4097292f146a7bec413c35f88700ab16fbbcc80ccc200ab7aaa164ad25c000bf24454388e979e00b963da9d1443cc200bd40808c38de47f00b7758288975d0e800bb2b1f6c2eee5f100b5316a3a862e6f900b7c29c14b171de600b173de5fdb0615e00b39db8071fbd2c100abb7ab8789b57e800a9dbd4a13017fc5009ff38e260dc3f0b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,111815,0xb12a53a9d35f08500b135077ef6955030000000000000000000ad3740fac43ad6e00ad6ec03fa5e77350000000000000000000a535b8170699aee00a7573211e2ac61900bb23aaf48ad88e400b56032698bcbeed00b94501ff1262d6900b3785416095056400b736a792abe61b200b13c8102dc3752000b3e922b4bb3884000ad93ce197812d4c00aff4ea6a639cad900a7fc4116ccc4e1700a7066d2e46d153f009d187685553e7ba⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨331,110577,0xad4a6dff7cc700b000000000000000000000000000000000000a97bbe8ec56eae7000000000000000000000000000000000000a1d81587c4e1f8000b72e38caea1f77f00b16c034845244e100b555206ac25bf4200af8ad27faf305e500b34c3d51fb96d6f00ad53619a903423e00b10bb0ebe46476b00a9b36c47ad7179600ad193cf98ca181e00a3ddbac83eb096e00a3220f723a0d974009906efe35a5c285⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,110057,0xb34425ce401ff5f00ad841e78579893300b16f438d06f3d7b00aba66b8d8ddeb4400af65e2092ebc92400a969bec8e00139a00ad1bc2ac9e8809700a5b65bfa74ce98600a916d36854c9cb7009f63dd002a937e8009f153dcb4e8a61f00939ea560290b01e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,110943,0xa558def8731d98a00a565abf5a519ee100a56e143135a64e100a1489110a03a03200a1868daad2306b100a1a9df6160c30934697c93b474c9bad5009b3232b33eee2d8009ba05ba8f7a2e0000af5f4d682d14e5900a99f98aff12cffe00ad8956cde3d964000a7bd86ea722020100ab76951afeb7c6000a573ce7e724a86000a91bd6f556f3f1d00a1c048ed63b943d00a3f1ed954802d67009be3c6e1d55cebd0099f947fa73a39990091085a7335e14d3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,112005,0xa16c0609a0bd51700a178e1cd48e648d00000000000000000009d6b781cc4bc9e0009daf290c245ee2f00000000000000000009554d70e769c6c600977ccebdb1aa90700ab749ad207a1af300a5b38db185d1d0000a99dbd9ecb9c30700a3cf6cd087dfc0200a788b19bcb1196a00a181db56fc29d1500a52f0a0bbda7266009ddc62ee125512c00a127daa6327ada700991968e92a9024100972c65911ec1513008d341ddacfc3e67⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨306,112267,0x9d8e8c99a9acb3800000000000000000000000000000000000099b6f9c896d853d00000000000000000000000000000000000093085e14d8e531100a78ad2d01cba7ea00a1c9f114a4ca4f200a5b63a69db3f43e009fe7da69a0c950100a3a20b1146534d0009d99646db028cb300a14743248b8ef2f0099fa10bb4059a41009d4a608514e2a7f00950aef2d5ff174800935118e9361be0e008925ab6fb3075e7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,112415,0xa3a73256a5e7811009de6ffd39edb0e800a1d4f3ea614309b009d02f2e41e13aa1009fbdb411a99a70d0099af90cd1920c4a009d5770f6ca015850095f9b607cfb2e8400994793a627955ad008f91e22f84dabf3008f450f376ba47ed0083d3d4385afe793⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,113467,0x959869338f405560095a7aeae7245ffb0095b1b650eb6ae4300917c1fc8e4cf1b10091c3a2853877e450091ec6172d8451674689084f77c5e28ef008b5cdf4f9f4d392008bd9473858e0b8d009fc6ce8fbd1919c009b0294f3bd9f308009df1af0be2e8df200990ec39084da3ec009bce8aab0849a2b0095b88ba0de2c866009955cde0e835ecf0093031e4553f27610095255cac9787592008d12b533e821539008b2b0c8ff2f35e000813002c4669025b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,114436,0x91ae66fa220d8ac0091bdac2f5ad6ca300000000000000000008da5d60e3d6964a008df4038e78d680d0000000000000000000858dfa707c855fb0087b52bd2dc57b0c009bde5ba404695d400970d0cd60b0ad97009b03f0396bfc0c6009518206009d3b550097e2c9bcab4894b0091c854f9c2afc0b00956cc7efbf33a03008f141f29450894100915dabc9453a724008941a687904730d008766bcd91b5ce08007d64f166a67005e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨278,114520,0x8dd7aedd924a4ac00000000000000000000000000000000000089ff5075d5295320000000000000000000000000000000000008335dd2bac9ae6c0097f829add6eb152009319bf77cdc5b51009712561b1bd6b270091264d4101c9da3009500a762f38eaa0008de487b0cd46aeb00918a81961f58243008b267377955c093008d88199d97a5fe60085340e228d7ef86008394804dd88064e0079572d0417b5729⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114504,0x950d85b65eeb3d2008f2b426a7efe1730093254985a1120ac008d388f892bd991e009111e10eaa22e09008b000b729f42a99008d9f483deeaeeac008727e3f917cd4a100898740847124d66007fd83b21efcf6ae007f789802307803c0075055ae851db2f0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115165,0x85ecb859ae288000085fe117b7b73486008704d2a2a3300f20081d19f206d2ea640083112ab264b95a7008327fb19a176d9f007958d83589fafea007bbc80b5ad545f2007d2268f0bdbcaf900911ef019bee0e15008b3dd670d851829008f357a48719b678008948154c5acdd2d008d1c2e7a9c0d1b2008708a7fdf422c510089a0154c397107300833651827659814008566a5591628656007d4da3a026c2044007b5524f4e5e265200716facfa856b741⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115505,0x830628f0a9ce81400830f072e6f0844a00000000000000000007f06b511ce9a355007f33f65da12e6a3000000000000000000075fd888d0b3b0e500791d77654bd1ce5008d29cba5ceb175f00874972cf3cfbb71008b40e98c9de8c9600855451927463276008928929355c0cce00831521d62ec50fc0085bf9bb7700c8d0007f51b1cbf817ce40081b20d71efae45a007994ed5ddf692a70077adfda9bde1644006dc074c38e8d4e1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114917,0x7f1b9dcdbb7a46b0000000000000000000000000000000000007b360c4e449d4700000000000000000000000000000000000007347b9e060640d5008932464d9453ba3008353089869ab67d00874bf42a6e9416d008160e48afdd9e48008536355010279a8007f23106f2d1ef5f0081dd615f24702e4007b63a5828e5f82e007ddcf122e1d1c70007572a70de28d9e000733c3ae272fd0690063d20aa2a1938b0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114524,0x8538c845a7a62e3007f5a50dd5af8eff008353ad7d504b802007d68fdbb8ff0fa800813caa60788345f007b2726ad182996c007dddd645c662cca0077504c44984d05e0079b5798bea7e13c006f8a5b79ec20ead00697ad2b4acb0a61005b9d0a0ca958701⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115492,0x75f8f61670befa900770a208a86c7876007711da9213fd2ec00718e57b7caf42e500730076439acc96c00731caacf700de1e0065eee496a1bdce5006b2ae38ccc708e6006b98d1e9b55ac7a00813c3b17ab05ce0007b5cdd03a486d82007f52ac80dd76215007964e6175a4c014007d31893509fe0190077171e5c1b3b2f10079adb8ba8fc92b700732e7c674f71b67007541485f2c5f994006bd9cf7f56eb039005fad445f722ed0a00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117172,0x71dbd36d4bcfd2c0071f35d676a9519b00000000000000000006d756d402323558006de3aeb0aceb1f400000000000000000006174c63a9293ced0067343471d934f23007d3247ec9eafe1100774fcb1d6ea2ab3007b42ee912f9a2d6007551a22d71cea0800791e17729c374cf0073017c46a938c960075907d814df6abe006f13d1fdfbaeac5007148a388080906c0067e8bc21d93170b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118245,0x6dc767fd5162f94000000000000000000000000000000000000698a63a0572afb20000000000000000000000000000000000005d8064ababa009400791fedcfa15e04500733a6e0a491c08500772cf3dcd8d11e0007139628d38117770075088dab3e556d4006dd938b2ea45fb900717267835bcb3db0069edfb6c0215bec006d3b8687a8302ba00637073ab996b6e80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119005,0x7509f3e2cc305f0006f219f3d18456e9007313dc8fbcc075a006d1e0f7f86bc2f5006fde8a41e3dc3ea0069a68cefd4aedfb006d448e8fe90047b006589f481cdaedfd0067f6a1755455a740059cb888649f98aa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 121181047512298808003225329874584062131008402730215793015409

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
