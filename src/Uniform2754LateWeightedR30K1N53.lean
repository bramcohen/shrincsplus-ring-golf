import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,53,30⟩
def factors := Factors.ofNum 4808 7882 5322

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3ef17d3d22a03d00d3ef17d3d22a03d0000000000000000000d5ef17d3d22a03d00d5ef17d3d22a03d0000000000000000000d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨228,65538,0xd5cd3bc812eda45000000000000000000000000000000000000d72c37bf2e9fba9000000000000000000000000000000000000d75cf114f1ccdda00d90c4625e87f4a600d504bb064b537a900d9661460265b89700d55c265dff6b7ed00d9dd5c63e13096100d5cdbd7df023c7800db3d3192b5301a700d72dda96c43d8eb00db9d0d37c1064d400d76911161de66dc00dbb3d62d511076100d19619c3f71ee83000000000000000000000000000000000000d7b606b49d5ec3b000000000000000000000000000000000000d91cf1d4d565086000000000000000000000000000000000000d94a6b1dd6cc24200d7199cc51e01bcb00d5ef83b027cfe1f00d777d9b3126df9700d74abf19ea99c1700d7f4d58ab5c1dab00d7b68381e8c5ea700d94c570843ecad400d91e84d2e28973800d9addf30f1da11c00d95615a8f78a7ca00d9a7b592802da3a00d34ce8b6a3cbac4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨386,65538,0xd9368c8b2c2418900d90062cabdcd4b900d951781394dd36400d914575667b28dd00d96029e87e08c6d00d917f7dcc11616600d9542f8051ca3f500d7f69b9cfb178af00d9064b3b497929f00d70ad69ec547dce00d3c3edc04f5f0a700cfb86ffc5f680e3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨440,69229,0xd76758eaad0244100d76c4d02504436700d76f8ddb16848c700d5ab0235314fcf900d5ce8b686808d6d00d5e2cade4a069a200cfc83c11d5650b200d30a3fd9bfcace900d35cd9e30420e9100dd204500dbd116d00d7f8239651ea01500dd0962bb30073ce00d7c8d35669a49cc00dbc5502fbed8aa800d771c544cc4ab0700db55f02b82046a800d5efa41b416911800d9820dec3a1b12d00d38f676fda59d1300d3b42805935366c00c9e27d0b84068d200d7671ff81ac851700d76c140fbe0a43c00d76f54e8844a99b00d5aaacda34c005e00d5ce360d6b790d100d5e275834d76d0700cfc6bac35015f3200d309df861e7708700d35c798f62cd23100db354e599ad264900d7f7db8c5ce2ddd00db1da11440d0ed900d7c890d1e1606ff00d9e95220a23412400d7718c523a10bdc00d972a3e0bbd596300d5ef4ec044d947d00d7a34dd59d12a1400d38f071c39060b300d1b7513d7efdf5100c9df3fd95616f7e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨639,76584,0xd55b2ac2605a4d400d560444e34cf6670000000000000000000d3666c19b5f4d3800d383643ea55ff140000000000000000000cd51aeedc3c31ac00cf5aff63f9d7ee900db717c3a048858300d737b35921aefd500db31c15598b01ad00d5f908b55a2228600d9cdf91bc21f97c00d563c8624cdaca200d92fc8d55ce7b0b00d3966cf6b31b19400d72044c67274afa00cfea62b66cd685e00cf47277d847177400c71fea6fb90c7330000000000000000000d55a86ed4c33b4300d55f9fd0903a0240000000000000000000d365473c079e06400d3823bf5101d6600000000000000000000cd4aa5b0c0409e300cf575d19e245fd900d98f2ff9ac9a65100d7374ee727772bf00d94ba37d0cc6dc000d5f851cedb08add00d7f69afd98f292500d5632371d0cec1800d74c0564270d10800d39542814cf1b0200d53c1f7152b5c4500cfe6ae43c58ed4e00cd5a852762c08ce00c5f1f1838c9bbbd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨542,81802,0xd31af0bcc71d6fe000000000000000000000000000000000000d10b10083930a7a000000000000000000000000000000000000cb1b6076eb5fc9600d96a54cd51542c200d52a3d6fc60c7ca00d917aa5121c1dae00d3c0d09f9bb0ead00d78476d7df0327500d31eb026e6fcb0100d5ccaa231521c7b00d11e9434851693000d3779541353fd4900cd021b6aba626be00cb8a9818876c09800c31d042932dba17000000000000000000000000000000000000d31991db6f368bd000000000000000000000000000000000000d108b4318b59f63000000000000000000000000000000000000cb0e5a6ab974b5500d7893e8811700b100d5296b25320b22d00d730eb2bea5473e00d3bf4a60b6ff4cf00d5a90069a1dec2900d31d4fd9b0c785400d3fad5c57a249a000d11c2fb055b872500d19f927a29fd5c000cbf66588fe7a88500c9a5b6f02dbebf000c1ef4a1b87b103d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨499,85935,0xd544e13e92a06cb00d1df0b456d4663100d3de0b06909b4a900d153a602938763500d3372f98a68135300cf8dde0888b1c0900d152c280140191d00cd5ac3f0aa1ad2400cddedc982745ce300c7b0c400279631f00c5d6517f318e25e00bdbdbdcbf34f565⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨388,89654,0xcbd0a87a1acad9d00cbdebcb08fa856000cbe7fbd5616e71700c92ce7aeb1f00dd00c95df0961e7238c00c979e10f51f90d068c15b4ca22dba64500c395993368a69b000c50dc834989d54f00d3aa81acb47639400cf529b2d49b42e000d329402c946386500cdc77579e3db77e00d1687a68909af6700cbee488d8132e6400cf62f01c709e24e00c98b9bc354f29dd00cba956f9eb606a900c536c6aeb5560a000c37af36da05e62a00bb359a02f988a9a00cbd46934cb2d55000cbe27d6b400ad1300cbebbc9011d0eca00c93066bb918df3700c9616fa2fe101e500c97d601c3196f2a68c16fe7c5949b27100c39c926cae8932d00c51144d13b8ea0e00d361ff9b23900f900cf54e74f2e4736700d1f073fcb2457a500cdca9a7a06edd9f00d12e94b8314e8f300cbf20948319561700cf2cfa2685f65c400c98f1ad0349083700cb7113c48a7659f00c53a434b584756000c3455bf128f70d200bb4005507c65250⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨462,92404,0xc9193f24485976400c9214e023ccbfee0000000000000000000c579597d38af9a400c5b22ee2eb2bd4b0000000000000000000bf1cb2b3942a70b00c114f726ead139b00d11274e446b357100cbae75e3277d8c400cf7346677642be100cb18aa657f881a200cdb520112de160100c926e99b5411f8700cbaa3df8dc9771100c5d80b75523d0ba00c9143f18ee96ba900c186c523a59e8a700bffad9d028fdb8400b78de51e02de3db0000000000000000000c91dd809a714e8f00c925f2035b66b240000000000000000000c5815b0c88d59ab00c5ba7833ec8ddbd0000000000000000000bf2bad39d0b02ad00c11d97d6bb376d300cfc891d3398c66300cbb488d58386a7000cf36bbdd5c61e0d00cb1cc06c22cb48100cd6f7a51475c44200c92b952de01c91900cb692723ba18d4500c5e0824f131e9f600c7da1da1f71868700c1900e176339f3600bfb4c5f148c797600b78de88317b88de⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨553,93572,0xc559975dad148b8000000000000000000000000000000000000c1f5d86087e2c5d000000000000000000000000000000000000bbe0e83bf86914a00cd4f968210f148d00c905cdfb34fe83600cbc1172f0f5f15500c75207401a6ea2200cb067f4c695da2b00c5613929b7adfe400c9007e1e146001c00c318ec441ca17d000c55182602c36d5d00bda32c15a94123b00bd32cd018ecad7c00b3b1c3df26f8915000000000000000000000000000000000000c56ad123b439abe000000000000000000000000000000000000c30aac64c81355b000000000000000000000000000000000000bd11ba0adcef85500cfeaaec10d65cbe00c91133d603c78f400cf48521aff94db700c7612596e30002300cd7fd00169cfb9100c57289e41d6768d00cb7708675b2aa0900c328fa5d2a2b2a600c7ed7df13ea5ed500bdc7243d14931fb00bfc097605718f6a00b3e664723873ec8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1225,94028,0xcd26ce51317623e00c5521331f8461b400cb8878b996898f600c3b3c7dee3a0b6000c9c73687e15a01e00c1c6d887ab4cb6300c7b4f68fb681e4700bf62491f99047bb00c51106d4814906e00b9e25d81622b61900bbe625ea35c940200b11d4a6b73fd63d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨706,106560,0xbf7b07087f4298d00bf880b25c41d77c00bf909795bcb1e0200bbadf0dae13a36b00bbf2f8420c6213100bd0d2697571686668b50e10a5d3e938500b7135aa017e971400b76afde4705a79b00c93257d2915cf5900c38de916a5a294c00c767c100b7c6ef000c1c19e84b22df8400c56da23b589992200bf966a8d7a26f2900c332666173906c700bd19a147c44e97d00bf4b0f56919dee600b7a0a07662f60af00b7302cbdfce2f9a00ad9d4d7629606b3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨285,105449,0xbbbd8cd9b05141900bbcb47d9a1193810000000000000000000b90f41c8bde167200b93783d6509872e0000000000000000000b1918931cd322de00b371699528d28bc00c559ad719919d7700bfbb68ebd551b2f00c39a6becc32d39700bdfb670e73fdad000c1a8b8c7c2b9d4e00bbd4da66699a0ac00bf71233d111076900b952538138761a900bbb5fb197a4880d00b50419715d5a66100b37d71851989b0a00a9d9ba450f0c69a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨339,104556,0xb910b1e0acee792000000000000000000000000000000000000b5693ab5380a4cb000000000000000000000000000000000000af41e3c01cb0d9000c190c743532bb9c00bd003391144dad100bfe0a77727c55fd00bb28a7c4050835400bdf8db43c514e7b00b916ee8a1e8730a00bbbe9a62a6cbd3a00b593eea80551a6200b90c7399fde052a00b11301c5569d12f00afb61969e32adb500a5f60725b9d5513⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨426,104279,0xbddf14b9fa8da3300b9301b7c92a283300bd1fbc4a18190bd00b7607cd6ee1508500bb2d9ac058ab41e00b54971ff0cf9caa00b9064dd4c948f6a00b1c6c3f95c1db7800b5293c54c88acf600abfe61bbf82720200abcdbcf1fc138d400a1d2111efb15254⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨305,105237,0xb16121b7f9b27f400b16cca1b9d9a38f00b174722b5aaeb9600ad8aef3476990f400adcb3db677165e800adefe1d33ad0d8768a5a9270e12b023e00a7dca0096ac5dc700a93d4f0825016b200bb215573776c93e00b56a34d1db0b97b00b957465eb2e5b9900b39d8e119c0c21e00b7604498c05303300b179a98bcde742800b5275126e87047200af03910dd513cd300b13702c7fba64e900a96da7af30b464200a9001936ef7f5e7009f3f2e489cd3be6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨270,106137,0xada109ad1fd18f400adada6b86b7c8b00000000000000000000a9ede081a5091ec00ab1c37dd47809ec0000000000000000000a356de534c3b04e00a541571659142ab00b7554994de7effb00b1a69e4adda9c6600b5921e787fc589500afdfb88ce22f04d00b39c26458c8417f00adb670a08edc52600b1602c3f0ad1bfe00ab350d8fc290c2f00ad94d90f3eb6b4900a5c764ccc0fa44300a54c60727037369009b8d09278044d3f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨301,106246,0xa9fccdc3b3a1a4a000000000000000000000000000000000000a747452795f8bbc000000000000000000000000000000000000a118929adb112c200b393b75ad4bf62300adf07940b21d61200b1dc0c99ef817ff00ad1a6fda2b13e8b00afea9fde6414a1b00ab04313f94c13ae00ada7f716b6039fe00a76e98fee8dde8000a9ee8b98f2b48f200a1e2066381e5a9f00a190de4f95cb94a0097b670344a9d371⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨399,106391,0xafe3f8b3903786f00ab27464b6801b8500af1cc2824dcfe0700a94f208c9c66e8c00ad240168b34c95f00a7321a63d5423c000a9efd354562cad500a39b91de23e033200a711ab1fee16c86009dc281e11d9b9a1009da938b87e61a0900939fcc2d52c9370⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨278,107467,0xa347aa5044720f100a3527f3fe6a2a6100a3599c6f492b4a6009f66eee8fc681d1009fa121bba3b27dd009fc24ae1046ed8e68978461da35093ac0099ab80a12a96b36009b1b7ae7ba7672200ad23ad6f4f6262b00a75f0ee4a47f1ea00ab52d4e3551fa8400a5885ac3fab1f2700a9543cac5b040fd00a35e753227ca99d00a716fd9eb0ad00d009fd755c9601ff6a00a31fc997ba43090009b46279d7620a2a0099e08789d876a21009122729e61d1363⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨245,108317,0x9f83aef75eb4b8c009f8f64952807efe00000000000000000009bc38678f03d9c0009d038fdcbf153ee0000000000000000000953d2ee3708adc10097240beeed4312900a9573142c79e1fe00a398f5240e4f8c100a78c47816288b5000a1c6e9f46ca91d600a58e12b6bab1ba7009f978d472851c9300a34d984acf2b423009d1a1384d590d1c009f791f24c59b36e00979b039b996c71800973b53a573fb6ce008d6e2cbe84f0f6a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨273,108301,0x9bdaf07ed76bc5f000000000000000000000000000000000000992d5572c21be800000000000000000000000000000000000009305aa65661538b00a595ac9d46a5c9c009fe097bf4fb4b8c00a3d56abb3e2e60a009f0c537379f091900a1db045d4f8ae27009be5b2e6be8e2a2009f93927da447bf600995115d2ab7d08b009bd0a79b49249d90093ba22c045cb3a8009380e9553ff764c00899aa9dba64fb14⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108309,0xa1e6e4333d43c4a009d1e81ca3e402ea00a1198515641a97b009b3fa21acecb421009f1bf87994a759100991f759287d4072009bdb477630a559400957e3b44fb1c07f00990417c20c14f63008fa65adcd008514008f9cf5a74bdceea00856e74fc7120a07⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108956,0x95396f971c05df50095432c99e87e912009549ac4fb5d834a00915ca9421d480cb009190cb058e8ba480091ae43a856c8f60008978beb94084744008bafb767540d4d4008d14d1676fcf718009f229e211041f1200995532d22ef88cc009d4d2d140a00cd000977874f99d23650009b4b12a1d127a3d00954dfa12855dfb900990d86cef16a1910091c0c9182aad1d7009517a8f43559df9008d3b7b3fbc7eadc008baecee39e67bd600830b29acd83c4b8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109206,0x9168c231891f33800917389ecf736f2100000000000000000008da236a69fd1874008de05409b5a4f52000000000000000000085c02c5a5f37d800089024e8fbfae95b009b49b260b52280e00958213345776fa300997923a0a0fe8c10093a98f1259cb260009777ef0530d66fe00917af001111a209009538cf78e0bcf34008f0484336fd90c500915e677dce00e9c0089703e614a1ad290087731a7c52b1ecc0079b94ef6b30409e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108966,0x8d9b0ddc0917fb100000000000000000000000000000000000089f493a3f0be85500000000000000000000000000000000000081e65dd50de97d200976bffadc5786f60091aa1deb918f69a0095a17ea53f46fa4008fd7667da626f1a0093a1da50cf8e12f008da4bb1627ba44a00915cbc8974c9e97008b1af66c27302d3008d7e304290d7bb7008537dde65b2a677007f547f0a5a2d67600730f2fafbc4381f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109226,0x9391160affe8093008dd508d439e84d30091c984e6821965e008d016e84a5781b7008fc2eed68d6f2680089bff9d30d9b48c008d6867ade9c6eb00087104a173cee6e9008958386fcaf5aae007f1d0f32f43400900770cea8658c21d700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111089,0x85875978cda6eca00859c0fd9818ce820085a7ca12b7880170081368d11add540000819352e29a2278d0081c0ff5d6bfbcfc0075603b33e49bfa30079aeb9d5e82503e007b26d37ea1c4890008fac5564e3cda940089f1554f8c4ac79008ddd0b5f3486468008908d10e1fe4710008bc02db8ae2c9610085afc7ba2f869c9008945d306899cc060081ddda1c40588cc0083dff298f8b681f007b55cde54963d710000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113755,0x816d8f08171069800817fa27a2c8f4cb00000000000000000007d18d69ff196db8007d711b84ebcb6d00000000000000000000710950c5d28b19f0075bc26af4fd5001008baaccedc5110190085ea8ec06cb556f0089cf04a107e4af50083fb3c6f10625930087a4cfee33ccecb00818b9f6a9bf6e2100852ac6d39e28652007da77f9bacd0d5a007fe00204054738600776075389c572fe0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115672,0x7d573504bd6acd90000000000000000000000000000000000007921ea5c26616c40000000000000000000000000000000000006d1195c767fc76c0087936db759fb6f20081cc5bbaf674c8c0085ae5b99aee0d21007fd3a0898efd6d60083803c3fd0c3e45007d64e40260ecc5500810e6011ee76e70007970b0ddda8c8ac007bc533c0b948be80073097c7984e38e90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116969,0x83710e9764f709d007da31863f312860008184da9b2f8d4f0007ba3cda4cd3ac92007f54e87b6f780b6007937cdcab5ecd4e007bcfbc8058eb3a100751e53322b88eff00776520a31b2c6b2006947108e8be23200000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 270391613340918436220736260314839753612103201765312440790746782

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
