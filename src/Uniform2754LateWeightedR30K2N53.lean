import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,53,30⟩
def factors := Factors.ofNum 4808 7882 5322

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3ef17d3d22a03d00d3ef17d3d22a03d0000000000000000000d5ef17d3d22a03d00d5ef17d3d22a03d0000000000000000000d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨228,65538,0xd5cd3bc81267cb8000000000000000000000000000000000000d72c37bf2e44b69000000000000000000000000000000000000d75cf114f15121c00d90c4625e837b4400d504bb064b0b22c00d966146025fa33a00d55c265dff091e300d9dd5c63e0ac14100d5cdbd7def9deea00db3d3192b4d5ec900d72dda96c3e28ab00db9d0d37c08b9bf00d76911161d6ab1e00dbb3d62d506999500d19619c3f1ddb29000000000000000000000000000000000000d7b606b49cddfb8000000000000000000000000000000000000d91cf1d4d50d760000000000000000000000000000000000000d94a6b1dd65516e00d7199cc51db693b00d5ef83b02744ac100d777d9b31207cdc00d74abf19ea3b19c00d7f4d58ab536c5000d7b68381e84522400d94c5708438e05900d91e84d2e231e1200d9addf30f15949a00d95615a8f7136f600d9a7b5927f7e7f000d34ce8b69ebd5e6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨386,65538,0xd9368c8b2ad610100d90062cabcce7cf00d9517813936565a00d91457566694c1700d96029e87c6ad9400d917f7dcbfde5a400d9542f80501414f00d7f69b9cf890be200d9064b3b47d03c000d70ad69ec2fd96f00d3c3edc04621e7800cfb86ffc54097bf⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨440,69229,0xd76758ea554f2ae00d76c4d01f88b99300d76f8ddabec84fd00d5ab0234a777c3900d5ce8b67de030fc00d5e2caddbfe6c4800cfc83c0f242e76400d30a3fd9122ec8000d35cd9e255cf66700dd204500a18cbb800d7f82395e78d46300dd0962baf88f73300d7c8d35605d947400dbc5502f5ae718200d771c544748bfc100db55f02b2fd1a8200d5efa41ab738b3100d9820debc7b474e00d38f676f2b993c800d3b42803dfc9e1c00c9e27d0b7b8d27a00d7671ff7c4048d900d76c140f6740fbe00d76f54e82d7db2800d5aaacd9ac4ecee00d5ce360ce2da1b100d5e27582c4bdcfd00cfc6bac0a53448c00d309df8572703cb00d35c798eb610db100db354e595c57e4900d7f7db8bf3b4cf500db1da114052e6a600d7c890d17eac9c100d9e95220364918300d7718c51e3415ec00d972a3e0626972f00d5ef4ebfbc0fbe500d7a34dd51ec765e00d38f071b8bdab1300d1b7513b8b5e9da00c9df3fd94db2f9f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨639,76584,0xd55b2ac14502ada00d560444d18732260000000000000000000d3666c18339d17400d383643d1d726cb0000000000000000000cd51aee8578263100cf5aff610d6ad0000db717c39125691700d737b3584dfb48300db31c154c619bed00d5f908b3f042eeb00d9cdf91a69df50900d563c8612fcce7600d92fc8d45d508ca00d3966cf527a174300d72044c53e7a35500cfea62b35ee28ab00cf472778799175800c71fea6f0154b5e0000000000000000000d55a86ec355689c00d55f9fcf785af7f0000000000000000000d365473a8dc24f100d3823bf390ba48c0000000000000000000cd4aa5ab8bea06200cf575d17124ac0400d98f2ff8a77166700d7374ee656599d500d94ba37c28fea1500d5f851cd75f56e900d7f69afc232d3bb00d5632370b83ffb200d74c05630fce3d700d395427fca0b93000d53c1f6ffe5db3100cfe6ae40d4591e700cd5a852171e544d00c5f1f1725cd4689⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨542,81802,0xd31af0ba777db49000000000000000000000000000000000000d10b10055d9857f000000000000000000000000000000000000cb1b606dfd074ab00d96a54cafc336bf00d52a3d6dc91065f00d917aa4f38f971800d3c0d09c6aa4c1100d78476d4f6182cd00d31eb02494edcaf00d5ccaa1f1c090ff00d11e94319da93a400d377953cf42c70200cd021b65e3278b400cb8a980b32c9c5200c31d042672d07f4000000000000000000000000000000000000d31991d929655f7000000000000000000000000000000000000d108b42eb735932000000000000000000000000000000000000cb0e5a613af242e00d7893e858b141b900d5296b233cc638b00d730eb29d76843d00d3bf4a5d9333ed300d5a90066759596800d31d4fd76890c3d00d3fad5c11de27d700d11c2fad75fb6fb00d19f927571188cc00cbf6657ec5acd3200c9a5b6e05ddce4800c1ef49f56ff013f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨499,85935,0xd544e139cfb8cbf00d1df0b3e2e2f24c00d3de0aff15b20ea00d153a5fd056504c00d3372f933afe09c00cf8dde00e96694200d152c2791c8d40e00cd5ac3e7c071aa300cddedc8a6e9418300c7b0c3e4c22f05a00c5d6517846b2eb000bdbdbdbab9b591c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨388,89654,0xcbd0a864e61c66700cbdebc9b15ed72400cbe7fbbfba5a2c800c92ce79988f2fe300c95df07fb2d10fe00c979e0f82e81c2d68c15b4c92b20805300c39599017b64dc800c50dc81764763e400d3aa819eef6adbf00cf529b21eaea21500d32940222df465700cdc7756921b262300d1687a5a305700200cbee4877bb393ce00cf62f00b064318200c98b9babbcd362c00cba956da444015000c536c68ee8d560a00c37af35dd736f9f00bb3599f4a78ec9e00cbd4691e816022500cbe27d54b1312e100cbebbc79559de8600c93066a55ec8b4500c9616f8b88a6c5e00c97d6004045778c68c16fe7b4cf065c200c39c92387d6615b00c51144b2e576dad00d361ff8fc176b9100cf54e74329bbfa300d1f073eb6dcba7100cdca9a685fec47a00d12e94ac34bdba700cbf20931567cf8b00cf2cfa17e5813e200c98f1ab792a918e00cb7113a9a16cd7100c53a432a69d5fd200c3455be395057e700bb400541c3585b3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨462,92404,0xc9193f08f81c4a100c9214de6a09e4ba0000000000000000000c579594787a62e900c5b22eaab0a04490000000000000000000bf1cb29fef7d0a200c114f6e5de5ef2500d11274d14224f2500cbae75c41c4781000cf73464b88033a400cb18aa4f497d24900cdb51febc92adb400c926e97f83938d600cbaa3dcd13581fd00c5d80b3b6fb6d8300c9143ef288f312200c186c4d91bb5df100bffad9acca67c8400b78de4ff752c14e0000000000000000000c91dd7ec4b5c50f00c925f1e5b0894d50000000000000000000c5815ad3219487c00c5ba77f7e67bd400000000000000000000bf2bacdb2d706de00c11d9791898717500cfc891b3b88d09c00cbb488b3d7b836a00cf36bbc61fd90eb00cb1cc054265ae7b00cd6f7a320894c9200c92b950ffebf9c200cb6926fee0c4a3700c5e08211578c86200c7da1d6090d626300c1900dc87d6b34b00bfb4c5d1ffd820c00b78de863b89912c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨553,93572,0xc559970e0e5ec75000000000000000000000000000000000000c1f5d7c0d29f3d2000000000000000000000000000000000000bbe0e71237f4d9200cd4f9648b95237a00c905cdcca2bbd0c00cbc116dc876d92500c75206feddb5bbb00cb067f16494566100c56138d98ca432d00c9007ddff24977b00c318ebf1fb36e1400c55181f4315efdf00bda32b409f5ae3b00bd32cbeb4f2252600b3b1c39fdb6ea90000000000000000000000000000000000000c56ad0bdf56aaac000000000000000000000000000000000000c30aabffe6c2a83000000000000000000000000000000000000bd11b92384f6c1a00cfeaae6d357807100c9113399207b48e00cf4851dea96233100c7612542a47680000cd7fcfb2460248c00c572897dc8bf32a00cb77080c81f30bd00c328f9f5e23fe6000c7ed7d535c7034f00bdc7233422a77d900bfc095c97f24df000b3e6642beb68cb4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1225,94028,0xcd26cdd925ef5c000c5521274485e60200cb88780dd8a21ad00c3b3c6d87f98f6700c9c735a7f06c88900c1c6d7484c6138d00c7b4f59021c0f2500bf6247d9e461db700c51105fa29d329000b9e25a395e1381b00bbe621da638b7c400b11d4994e68524b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨706,106560,0xbf7b04d2c260b5600bf8808e6e39537a00bf909550db8c28900bbaded2b5eb5cf100bbf2f453140166800bd0d248dc69079968b50e0f8919ac32a00b71356af610923d00b76af95b1b88cb200c932568f0d36dc400c38de7623226ab100c767bf653fd164100c1c19c68034d4c700c56da05e3665a1300bf966844821e85d00c332647aa7bcc7b00bd199f32bacedd400bf4b0c686df4e0200b7a09b8fa70306f00b7302b7078e67cf00ad9d4a78ec4b32e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨285,105450,0xbbbd87a5478197500bbcb4294a69474e0000000000000000000b90f3d49100d27400b9377f1ba60839d0000000000000000000b1918624b471ab800b3715fa800d25d600c559aa8a9725cb000bfbb650c63dfff400c39a6830cbfc31100bdfb6233c33173100c1a8b466c652c8100bbd4d515fe0da5300bf711eb8ff9798c00b9524e9ff5d1d3900bbb5f40a5b8446300b50413c59d152eb00b37d6e36320b3ab00a9d9b5f46b4e745⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨340,104556,0xb910aba6c547e3f000000000000000000000000000000000000b5692f8cdcfe0fd000000000000000000000000000000000000af41d3323fc483700c190c0780ef7b4000bd002f0a38bdb0500bfe09ea64b5ed9600bb28a20fbd35c4e00bdf8d0df42bd1b600b916e8426d6a78c00bbbe8fa0175a31f00b593e31ab9c0a0300b90c6b33ff24c8200b112f49c5b058ea00afb5b206a1ece9f00a5f5789e5d0d219⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨426,104281,0xbddf0dba10d2a3900b93014a2e9bfd3800bd1fb6dd20b554e00b7607346131b13700bb2d93581c5ebd900b54966addef62bc00b906451dbdfcc4d00b1c6addc2deab4d00b5292cec753519400abfe30bb9497c0100abcd504169cff1000a1d1a454daffe13⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨305,105240,0xb1610b53957f17500b16cb350b45729700b1745b1d1c6a41f00ad8ac9617d6825c00adcb14c2f73707500adefb71799f533768a5a8e2bc1e6fb7c00a7dc5198248b7ab00a93d2039e7b9f8e00bb214c6709f2acc00b56a26276da1d2700b957392d9f428ea00b39d7a11a68b0d000b760337f527cd7b00b179924fb02df4a00b5273e2f3fcef8900af037b1f4bf15c200b136e4105d6afc000a96d743cac967a000a7ffcb3219f14a1009f3ecab45678ca4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,106141,0xada0d900f8ae54300adad75609880da60000000000000000000a9ed8c5599ed2a900ab1c0b381b966c70000000000000000000a35643677ccdce900a540fb8175bce2900b7553215336e36100b1a67c8ab12953100b591fe5f5e6f84d00afdf8c5f6dfc4b500b39bfec304f46f900adb63ed20ef812100b160020295a395600ab34df3c2f4f92700ad949559551d65c00a5c6f9447380f8200a54bb4a7d731c0b009b8bf457c45c140⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,106251,0xa9fc618b93f467c000000000000000000000000000000000000a746e3a5bc93d6e000000000000000000000000000000000000a117c4f3378eb1800b393829b0e5702e00adf02e01f1265c500b1dbc564e0861eb00ad1a3f1af7ee07e00afea48ede33046000ab03fa9f447ffd300ada79a6e753045f00a76e33829621df000a9edf5f6f0afc0b00a1e11a330d8d53500a18f40f348e2cf90097b40ed0bd7ea4a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨403,106402,0xafe380b34667d7800ab26f109ae0920300af1c71c41c5d20100a94eb26e79c487800ad239f04a2cf5bc00a7319f44c8445d000a9ef021557b214b00a39aae3c1b4e4eb00a71102d8fee7647009dc071e72dd004a009da5f71d345f5c500939b6117063c5ec⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,107489,0xa3469953c0b796c00a35169e80d2896c00a358843aea8c27a009f6525da98a8553009f9f387cf07765c009fc04f4b19c7fbd68977f50d45bfd59c0099a7bd853c479a1009b1947a1987a8ab00ad2320afd84149200a75e48ae7165c6500ab52186296c93df00a5875c795b8bbb900a95358799c0583800a35d5b0ab98b68000a7160d428731da1009fd54e900af8c8500a31e4c802570532009b43c254031e9f20099d97a68abbc6d400911c9962deca8a7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,108361,0x9f81a16052d97e7009f8d4f048c4bbd900000000000000000009bbfff596ac49b8009d01af3e4da9a7c0000000000000000000953799e52404f350097203b0ac8ad5c900a95627b54cde57200a3977f74bbbb5c000a78ae03c432c81f00a1c5062f08b93d300a58c5baeb175c08009f957234f7bb3e100a34bc375b82c15b009d181fdf1280331009f762bbdf95ecea0097967bbcb7d8587009734e87a7e24ec4008d64b87ef291f8c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨278,108371,0x9bd745a08650919000000000000000000000000000000000000992a1be58e5a0850000000000000000000000000000000000009300152c784759100a593d3706d92bf1009fde0626fc40f2b00a3d2e92c0629826009f0aa853f15af0a00a1d7f4737e370d6009be1fc9598f1e4f009f905035e35e7b300994db06fef3b45d009bcb81834ce7d5c0093b2dec93b3556e009377c767af5deef00898e408755eb24c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108406,0xa1e3ad6c75b0d88009d1c5396bb7b23a00a1175d0fa3a3a1e009b3cd2fcae2f598009f195fdef4c031300991c631546c2249009bd5e31a957256a009578d348988a1c30099000e63f0c8a2a008f9c2b82a4eb696008f902b5e035974b00855faa3ff6003f6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109081,0x9534d059db8cc3200953e72b7c5adda8009544e0a5a8beb0e009155c9d40256f7b0091892ed50abb6d50091a63cc22ad708000896c39d4b8ef13d008ba396b4b3bb1dc008d0d48ba6363496009f1fdebd66f279b00995198153680f6d009d499420b1cb23e009773e986ca72c00009b46dd7d26cc54b00954922a20c8b379009909527567cf8960091b87f222d0a2f4009511b2783f0a471008d3303e3a744088008b9e3efa52535f10081ff342d8227d7a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109356,0x9170221d182794800917ac5117e402ff00000000000000000008db3124ea7c72df008df028e2bfe2bba00000000000000000008728842a39ba085008922bfdd797607e009b4e1cc4c94c6e200958768312616a1200997e654019397620093afc3c1e36670300977de62395b16e00091821214ba802a600953f1162c4f61bd008f0c1905eb3c02800916ace27d7c808e00898de1340fef6a800891724cadb3324e007f4a7d786e02eaf⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108754,0x8db743fc4f90dc10000000000000000000000000000000000008b1615f0758c20a000000000000000000000000000000000000839673a9239e8e100977da88d9a2faba0091bf6c003b9f6bb0095b746c154f0308008ff11b77567db0d0093bae7597edfee3008dc0fe623fe48f70091771c7f53ce5ab008b36ca1f12820f0008dad9283a86a3ac00858bace08aa6d3e0083cbfd7c27fc9f000770fa829f9f3b5e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108546,0x93abaf3b232e032008df52decdaf52720091ec2643bc7cb42008d160c39b62c9b8008fece2d9d03fa600089ef0265fef4926008d9681baa59ddec00873ee20cd73e7c70089a598588f189c7007ff46d74c02b0fe007b9e644a015b40f006f458debb0f83a9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109774,0x85cbb2ced0970320085e295e363163a40085ef8b518ba9ee100819bfd7646a535f00830451a5f76e01b00831f1048d10de25007740e9909d4211e007b7d022ee3594f8007d0440ff265da0f008fd6bac3d78189b008b127e807a4eba4008f0a2e732fcd867008929d2f57c8256c008d00e8e1a6c31150085f85fbf8d45462008989aa2c5da434d00832ff5a8c899a92008553a7dfe4b73b3007d2d7d4b13d14d20073440b2955f0e3600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111723,0x81ce1de32bb1a440081e2cd52735c84f00000000000000000007d9f9f287710f0f007f058456ea14f48000000000000000000071e3731897f9e1a007788e253c7b53f3008beb4fb087bab3900871c5e6cc74f399008b108de29d88ef300852e15440fad7720089012f8395c02360081f08895b704e68008585fa9ac761d6c007f26a44be06742300816b09c1893cf2600793720a76bd88210000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112990,0x7dd4309803e3bc600000000000000000000000000000000000079ca0dd84dc68910000000000000000000000000000000000006df284a35ec624e0087ede34a05b296500831c7cd3f0eda9600870efb51dc95b7d00812acf84068c7f30083f9e082098602b007de4a09cdaa273600817d6a120f96c2f007b16e87dcb64fb8007d677ac4cea31920073d5af14cb151870000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113950,0x83e4fa2a53552e9007f16576f80ca76200830763826e7c45e007d20d9d6896f0db007fe31037ac43c800079c7c8d4a6a0599007d5df510189fb8e0075d2deffe6dc329007923cb9c53ccc63006b29fbc583aa6a70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 80088971293128294017821426761664936237085136467926384190993150

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
