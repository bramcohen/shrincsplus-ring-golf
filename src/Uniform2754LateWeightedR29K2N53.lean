import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,53,29⟩
def factors := Factors.ofNum 4872 8158 5415

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d50036f9d4cac81000000000000000000000000000000000000d70036f9d4cac81000000000000000000000000000000000000d90036f9d4cac8100d14044b849fd7a100d10036f9d4cac8100d34044b849fd7a100d30036f9d4cac8100d54044b849fd7a100d50036f9d4cac8100d74044b849fd7a100d70036f9d4cac8100d94044b849fd7a100d90036f9d4cac8100db4044b849fd7a100d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨247,65538,0xd72388feb750c9900d7007d6aae134b000d785185e7b8932600d75667ded7a102c00d9033e2c8d0594600d7c5f97ebd0dcc900d9580e15f9d02f600d9289fa37cf15dd00d9bd07b6144537400d962293119ea03f00d9b6b096be3484200d359a0e146f2911⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨197,65538,0xd921feb52e4753b00d92400c48252b6f00d92552632f1095500d7e5a66faa8067a00d7fa9f526135d4c00d903493843a5d1b00d36958190c43bb300d57eaac50f7c8ad00d5ec4cd2683000400dd25e97fe91a2a500d90e14adc64671100dd3eb468fc752f000d922dfa7daba6bd00dd4b74d9479d21e00d9263867d2de35300dd3df0d90e6925b00d90713d2b04dd2900dbe4c08974590e900d717b2bd5cb139f00d76c8efa317920900cf1055aae1dc1ce00d921f6893b5d35a00d923f8988f6898f00d9254a373c2677500d7e596b67ffbdb900d7fa8f9936b148a00d903415bae638ba00d3692779cf77d1900d57e9275711695f00d5ec3482c9ca0b600db43336104fafca00d90e0d96d3bda4000db5ef5866b32d0500d922d7e00463d4a00db6d9bb086d279f00d926303bdff417100db5fa36d226d43f00d9070bf61b0b8c700db0be0c7a17ea9100d717a6958d7e3fa00d57d70f2600752600cf102a900b6beca⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨216,69310,0xd783417cbb2ccea00d786fdec703fba40000000000000000000d5e24b098efa69a00d5fcc16adc5f9af0000000000000000000d14a949125b8b5400d32007864e5f9d200dd32e86aa0c6cbc00d90c7b74bc9a3f400dd1a6d5e4b0a4a700d7e6511501c79ae00dbe25d56a1a336900d7898dd7833919c00db6bda658783f8700d706f749df488e000d996fbf1c811acb00d381f21734292c900d37a7585c4259ba00cb527a64880e3220000000000000000000d78274155dbfa9e00d786306ce2ac7700000000000000000000d5df555e54b762800d5f9cb1e48938800000000000000000000d1386d7107f4f2900d316f037c2019bc00db54dc9c165286400d90c5a0addf489600db3aa60496a95b100d7e5e15718e4a8f00db0d82669a9a87700d788c0477afa6d200d9985c5d866a25d00d7057bf063e109400d7c9bbf11238a3100d378d87e0d2dc2400d19eb9f6e4e040300cb16aededadea54⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨204,76878,0xd578cdbaf0e4232000000000000000000000000000000000000d395e620eea11ad000000000000000000000000000000000000cf365563277407b00db8f49c4e6cd70200d750cd7363851d500db49831ec2e84b100d70fe54476cfc4600d9ef65fe9875c8c00d57c98a5d9ea2b300d942a37120428a000d3abaa8b8883fb500d72c609d8f351db00cfdff9dcbb41ce600cfeceed557569a200c78125b2dbb1456000000000000000000000000000000000000d574655fc16dcad000000000000000000000000000000000000d38be0c7381c6db000000000000000000000000000000000000cf163d370a4270800d9be926833c020400d74f64ba57223e400d9720b5988041af00d70e1bd1eb78c9500d9171b955d006d200d5782ea7a3ccd9100d76d6ca02793fe500d3a191b21fc21cd00d5557f50b8580d000cfbe2773ffe735800cf11bc8c831a50200c73765661b8f7f0⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨322,82440,0xd7b35a91f97e10400d539bd652570a1b00d7500ba4adfd26d00d3d2ecff1e503da00d5d1731a5d98fa300d32482a8553939900d51334467c57bfa00d119c8ff2486c6d00d1bf4dad4b7c0ad00cbcb6ca4193340b00cb390d249300c1d00c3395a8d2bd5868⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨463,86734,0xcf7963af071bc3100cf83bd7c5a9fd9400cf8a89ccca0024000cd11eb1c943abdf00cd39c3bb339750800cd5077e7b7ed19600c554f8dd2479b1c00c7ad8406f90781000c91ddded32263fb00d732f4429529b9500d1ede4af3eadc7c00d5bbe665a89945d00d159f7edc3c36f800d51ae386fac365100cf8f2b76e0ab92900d32af301efe0d5200cd5ee01a2f915c400cf99b02551c14d900c94962df6d571f700c7ba32579043f9700bf6226994d34dde00cf7ca9e9c8a60e700cf8703b71c2a24b00cf8dd0078b8a6f600cd153d71bb0457c00cd3d16105a60ea700cd53ca3cdeb6b3500c56baaf185bcac200c7b5a548961ddcf00c921ee8e00b16dc00d70408b49fc846e00d1f18949cf4c0a300d57a21dd4db19c000d15c90d60cd7eb000d3e41fd1bb8ef7b00cf9271b1a235ddf00d301f67cff87bd800cd62326f565af6300cf67221a78376fa00c94d73803be24d500c76f004c537baed00bf712e8bab1dbb5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨466,89717,0xcbefafc94ba567200cbfc5ccb4e1db2c0000000000000000000c96f72eb90d7c7b00c99ffd4db4f26550000000000000000000c31fa718321a64b00c522d94abc4b48000d3b1193030317f300cf57c0baf39f48e00d32ed2a0bb68c5600cdd1314e302b90400d1751cff85b60bf00cd0295fc9ae7f8600cf830bc8134a96e00c9c0407aa38868900cd139e6ed43392300c59b9030c690ee800c50e726e6d12a0100bbbf29ad4ea28730000000000000000000cbf87f05795c6ab00cd029fb4e4aec240000000000000000000c977d58dabb796800c9a8a41bbc196f50000000000000000000c331f7fb08e75f000c52d30ab6c3570400d36fc580664a09800cf5d0a11d444dcc00d30298e37f2ca1600cdd89590d0227f200d13fdb61ce4c34000cd070de63cd87a400cf4dffd279c881600c9c9128b080037a00cbe00f99618e81700c5a6abbc673997300c3d8dceac433d9300bbbbd9d941dd792⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨537,91147,0xc94419696f5569c000000000000000000000000000000000000c5f849d13ba9dc4000000000000000000000000000000000000bfeda40f8ae045200d11f28549dbd5fb00cbc4ea4c7be6cd800cf8b9ab7af8269300cb2df1965973a1900cde076a5ab679db00c94a858dc271c6b00cbec28df15c4f7400c716ea686f0cd0a00c957645bfaf4bc200c1b7d0a2540d1ca00c14b13c1f02b9e100b7de5b1d7bbe18b000000000000000000000000000000000000c94d12b18295d06000000000000000000000000000000000000c7049cfb6a0166e000000000000000000000000000000000000c106cf59f43066d00cfe83be6d7cbff400cbcfe316ac0bde900cf522fea451b73600cb358d97a26a9eb00cd9c359210d2d4000c95394736997ae700cba8da39c26f93d00c71fb18e6efe60600c92ae8bea55f15b00c1caddb29ee68fa00c119ae0c5c2187100b7e40a70ffd37ba⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨684,92065,0xd113fa14d2812a700c9321ee531a825100cf77d867765e81800c7939b4631edd4200cdc079132c8bd9300c5b1a650f639f9700cbbca12d6a9f92d00c35b739e6b1d7f900c91f306d12a399400bdc61ec798242c300c10aa1ff4427a3a00b3f5263cf62242b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1000,93149,0xc1e3bbadf7be52400c1f31409e0a4e9100c1fd28128abf52b00bf39475b896c2c400bf6a691a876a2d700bf8667bb53537f200b7b64cda1a6bf5200b9c569103d626aa00bb28fe46df927bc00c9e871c5742420e00c57dd29ab050a5c00c9480ab45b4933d00c3ee63cd5aad01a00c77f19ea8a31f9f00c30202ea85d27ce00c56f8ef94d5661300bf982b6abda01f400c1c0dc5b719b87d00bb5402993f65bb600b9c661b318654a400b1918a1aff3d6f600c1e3bbadf7be52400c1f31409e0a4e9100c1fd28128abf52b00bf39475b896c2c400bf6a691a876a2d700bf8667bb53537f200b7b64cda1a6bf5200b9c569103d626aa00bb28fe46df927bc00c9e871c5742420e00c57dd29ab050a5c00c9480ab45b4933d00c3ee63cd5aad01a00c77f19ea8a31f9f00c30202ea85d27ce00c56f8ef94d5661300bf982b6abda01f400c1c0dc5b719b87d00bb5402993f65bb600b9c661b318654a400b1918a1aff3d6f6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨468,93929,0xbf2573e79c3a28800bf2df9100bce33d0000000000000000000bb92925bcc54a6200bbcc764809e8c2b0000000000000000000b54e122cf103aa900b736dc92757b14a00c726e888c5a821c00c1cb6d590ded5dd00c5892a4fc3da31100c1276edea813ecb00c3c9d6e7c6b2d0600bf33e7f73fb3c3700c1bed2dc9cca93600bbf2ff6df5d677c00bf296677dfd9b8000b7b0e6e6bf8b89900b72919836e9c83d00add5adfa51736fd0000000000000000000bf2573e79c3a28800bf2df9100bce33d0000000000000000000bb92925bcc54a6200bbcc764809e8c2b0000000000000000000b54e122cf103aa900b736dc92757b14a00c726e888c5a821c00c1cb6d590ded5dd00c5892a4fc3da31100c1276edea813ecb00c3c9d6e7c6b2d0600bf33e7f73fb3c3700c1bed2dc9cca93600bbf2ff6df5d677c00bf296677dfd9b8000b7b0e6e6bf8b89900b72919836e9c83d00add5adfa51736fd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨545,93894,0xbb6e0ffcd10d11f000000000000000000000000000000000000b91032dedc7346f000000000000000000000000000000000000b314985ac5391fc00c36204dadb9706400bf13cb9e8645fda00c1d8f2e41c4294500bd63eb0684fe32700c1151e89582d48e00bb7612014fb9df600bf11a2be5989d5300b92f384d0ad548100bb70dd8f2caea2f00b3d65bc4959efd000b35fea4c63f5ae500a9ff890ee6761eb000000000000000000000000000000000000bb6e0ffcd10d11f000000000000000000000000000000000000b91032dedc7346f000000000000000000000000000000000000b314985ac5391fc00c36204dadb9706400bf13cb9e8645fda00c1d8f2e41c4294500bd63eb0684fe32700c1151e89582d48e00bb7612014fb9df600bf11a2be5989d5300b92f384d0ad548100bb70dd8f2caea2f00b3d65bc4959efd000b35fea4c63f5ae500a9ff890ee6761eb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨662,93777,0xbfab513e63591f100bb4d1276f74bf8700bf1d91d613880a200b9adcb79c31605400bd4dad46af3b61e00b7c0acc3da259ea00bb445c657faf14000b55c25163cf458600b79e2850a1486c600afbed956f04cfbf00af80074f4188fdb00a5e605426d6f9b5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨349,107831,0xb57ff0ad2b71adc00b58d4c9891f5a8100b59612b388f5db300b1a3135e388a3e400b1e8b9da0e7588300b30834b5862a66268a9c40305f4f1b9200abf287d7adac09f00ad4b87f17074d2a00bf4773944466ca100b9a09a3a779aa9500bd7b8993ef9d9ba00b7d0491441cd87900bb7ba4110547e0700b59c0cf534324c100b936f779d81f7fe00b314cc28472be6e00b540c22cd5b118200ad7de0da0e8484300ad082b5d323a5e600a354e56dd5e1a5d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,106703,0xb1b8f17c4d294a800b1c6eb109f22e0a0000000000000000000af023b339a9dff800af2a42d142f894e0000000000000000000a767f1248d9583e00a94fe078c67cf2400bb6731faf47b5c500b5c7383be847c7400b9a4f54351ee05000b500c30e7aa131c00b7ac305b872c33200b1d0a9b86e8275800b56b5148b30628000af44f051645b49300b19e8b5ff43c8c100a9dbaf1f4a9a38b00a955ac51520b56d009fa1ed8a583006e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,105853,0xaf084ed0c23c2c3000000000000000000000000000000000000ab536ffd242474d000000000000000000000000000000000000a52492d3924eb3500b797924529bece700b30162ed02a330200b5e243e9f49349600b125aed48b39fba00b3f1ef266861dc800af0e8e9ddded59900b1af0ee811eb9ef00ab7d5057553008800adf7869fcbcc33200a5f66795c318aad00a5951544fd386a1009bc76e789290a6f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,105504,0xb3dcaf38b725eb800af2b1d9ee72d84f00b31ac3b26897c5a00ad561dc4685bcf400b123fd4f794b66800ab3a409d565ee8500adf3206265fe3d200a7a87f37e7a0aa900ab1537b8012374600a1d313bc90e70d400a1ab9d5862e67e50097ab6506c313bbe⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,106306,0xa74d02c0fda8da600a7582183615f23100a75f6f2eed77f1b00a36f6c701fc8a6600a3ab73393da5c5800a3cda702260bf19689b8b7dea57db7ce009db74d3da8c53ab009f23f1c26226f3a00b11ad681a5c993300ab5e4c001a8907900af4c0fd93f34a3a00a98b8a5e53ee64300ad50abba2d2e28900a76468fa1eccd6100ab1695c4550130000a3e35b1d8e8b25400a7218d99a3c3fa2009f503048470124a009dde5bff878ef45009527fdff8f5383b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,107012,0xa3872a4c48b325800a3931bb8dffe37300000000000000000009fcaf116e1b64e500a10838615ca85a50000000000000000000993ff05cb17fb8e009b29b6d9caea55800ad496168f72134700a793eaa6bc8ae2a00ab80dea852a79ea00a5c68cb4ba23eb800a986e95058fa9c800a39b6e668770cab00a74afd01334c48900a11f5ef1ad9be6d00a379338c99f295a009ba4afffee2c839009b3799b0a044c6b0091723e725cdd2fe⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨295,106943,0x9fdc0e64e71ea1c0000000000000000000000000000000000009d30555c24bb7c800000000000000000000000000000000000097064ef3e3ac13200a9826af85daf00200a3d6fe26d9b820a00a7c4aecc4fd7d6c00a30a298e146012f00a5cf63354aa1f0d009fe6f699e22745400a38dda83a28ff68009d54f4a4170c59f009fcdace8ce7e5a60097bfe0da712c0070097788f802e997c4008d9a09fa5bf4add⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106951,0xa5ccede2df79a0f00a116e92f78063cf00a50dcd4cb95659d009f3aeae3f99e15c00a3134201d71e1ca009d1e2f1ba3e6a30009fd14e2a0c112cb00997f585a82b4eeb009d0032659d8c5960093a523fd89746ae00938fe50f207fc78008966bceedd7cb06⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107609,0x993559e68f21e8a00993f0bda126cded009945842e6a916e8009559b960f8ce9fa00958e02063ccc1ac0095ab90a41f2106f008d70f86ad22a9da008fab21236eac0dc0091125966fdf74ea00a3113043e8ba57d009d49caf994f36b500a13cfb2e384a980009b702441cf88efb009f3e68eab7493d5009949cd0df8005fe009d0586a598585180095be23e44f2c4b300991035a41f0f4f8009138e6ca08ab6a9008f9b16dc64e9f6900870433069dcfb3c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107886,0x956f217e15d5047009579cd8ee0c08a6000000000000000000091b600ecdfb16890091f3ff776989e3900000000000000000008b2b2781c68055c008d26f14b29980b9009f3bbc102fd73b300997cbdba40fd17c009d6e340cfd0a97e0097a98a86105c1ac009b7263a254a861400958121051d42b340099391c7dc8765cf00930e50d845412ab0095677e0034bae3e008d9442a3ee1c0a3008d142b80702436700834f741aa8e8a6d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107297,0x91b45fca190b5b80000000000000000000000000000000000008f170ecd13d2e530000000000000000000000000000000000008798f1a0311a45f009b6733b3fd918100095b1766738533e30099a2f53108d3bff0093e7f1cb782581f0097abcfc2c57dbee0091be1a0cedef1f900956eae00c23a9fb008f382990418c16f0091a84c84c7cbe6f0089908017f965c6c0087c4d13c9e60681007b0ea1dd4176e8c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107088,0x9791113b0562e6f0091e3ceb48346e3d0095d3b9c8e6b428800910ff8eff6ffa3c0093da79c087526fc008dea33ae9370a7200918c1a894204675008b3f3d3069abb62008d9f30c86153b1d0083f6eb850902919007f914a4feb59e360073407a54a5f8e75⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108290,0x89c5b98fe8500cb0089dc63bd59091ad0089e938f38c87a9800859adff4f1c9620008703d26bfe43cdd00871e98b3a8af938007b42199e301ead5007f7ecdb3dba617f0081057fb092a4e660093b7f7feb35ef4f008f081c2e654319a0091f852195e5b351008d2264e045db68f008fed194179b7dc90089f1f76d907cb05008d7e6bfbcc1ce8e00872f82e7d90569f00894d2cb3a0351c700812ef0902b0a404007735b85c2d468de00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110202,0x85c6df9a771e6130085db5186b17b3030000000000000000000819d3fea439b82300830453352ca2dc1000000000000000000075e53d25b6ef82f007b8abc2b592f525008fc9d5bb28b92e8008b10cdde4d30d86008f0174025aa15ef008925b5b8c9c5adc008bec43decec938f0085e8e3c74e2afc4008979dcc69f15d7300832571fb0b2da8c0085637bce95aef6a007d389da4ebe2d840000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111444,0x81cbc294079763e0000000000000000000000000000000000007dc6af67074ad4c00000000000000000000000000000000000071f45cf75fef71e008bcaf92a8d153e00087102d1bb797ee60089fe9199f088de1008521c31c298a9c50087e2e5f092bce170081dbf92dbe41821008570b70a04baaf5007f15282309df93c00815f942e3b2d20e0077d7e58c6ca13070000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112381,0x87c18f2074d7c86008309a2bd312e5110085ef11e401a80c2008117727600a36da0083cc1aa8cd8cdde007dbeb5e6b3fe245008151afd899974360079cf14a28e44362007d1d2ca5e1437e0006f2b1619ab068c70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 314018482071453895892567043765516629686388630791477229222502249

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
