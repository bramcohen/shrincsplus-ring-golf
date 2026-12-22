import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,53,30⟩
def factors := Factors.ofNum 4808 7882 5322

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3ef17d3d22a03d00d3ef17d3d22a03d0000000000000000000d5ef17d3d22a03d00d5ef17d3d22a03d0000000000000000000d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨228,65538,0xd5cd3bc814068bc000000000000000000000000000000000000d72c37bf2f5ebe4000000000000000000000000000000000000d75cf114f2d08ba00d90c4625e91587300d504bb064beb4dd00d96614602727d0100d55c265e0039f5b00d9dd5c63e246ae500d5cdbd7df13caee00db3d3192b5ed5cb00d72dda96c4fc92500db9d0d37c207cc100d76911161eea1bd00dbb3d62d526ea7800d19619c4022617e000000000000000000000000000000000000d7b606b49e6d09d000000000000000000000000000000000000d91cf1d4d61cd1b000000000000000000000000000000000000d94a6b1dd7c5fe700d7199cc51e9f79d00d5ef83b028f40ae00d777d9b3134466700d74abf19eb6068100d7f4d58ab6e5bff00d7b68381e9d430800d94c570844b353f00d91e84d2e3413cd00d9addf30f2e857d00d95615a8f88456f00d9a7b592819d36300d34ce8b6ae68066⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨386,65538,0xd9368c8b6ab23b700d90062caeb98a1100d9517813da8ad3900d91457569a6243300d96029e8c96d56b00d917f7dcf73f5e500d9542f809ed76f700d7f69b9d6719b6b00d9064b3b8f1b26200d70ad69f212675d00d3c3edc1a9744e000cfb86fff03c3c1b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨440,69229,0xd76758ebbfa922300d76c4d0363e066300d76f8ddc2ac1da700d5ab0236e14941300d5ce8b6a1fa53c700d5e2cae005fce7900cfc83c1938b566000d30a3fdbcd04aed00d35cd9e52dcb22900dd2045018fd6cab00d7f8239797e8adc00dd0962bbdd53ca200d7c8d3579f9e1d300dbc55030fc996dc00d771c545e0f5c3600db55f02c8facc5100d5efa41d002237200d9820dedc43660c00d38f6772156bacf00d3b4280b608da5000c9e27d0d3794e3f00d7671ff92b6a8f300d76c1410cfa1d3200d76f54e9968347700d5aaacdbe1ae70100d5ce360f200a6b600d5e27585066216800cfc6bacaa5730dd00d309df88283418e00d35c799188fa8c700db354e5a5bae86500d7f7db8da05744600db1da114fae397f00d7c890d3150061600d9e95221f86846200d7718c534cb730500d972a3e1df9a61f00d5ef4ec2008766200d7a34dd74a1af3a00d38f071e709b16d00d1b75143c90963200c9df3fdb04abf39⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨639,76584,0xd55b2ac52c3362900d560445104043e60000000000000000000d3666c1d7f8f7d900d383644282d78060000000000000000000cd51aefa2536ca900cf5aff6aed7341800db717c3c62961a600d737b35b32c05e100db31c157ab2021700d5f908b8e92d8f900d9cdf91f2b61b9d00d563c8651e5b6f800d92fc8d7e9c509100d3966cfa9d512c000d72044c98336ce600cfea62bde38a9c100cf4727890640e9500c71fea724561cde0000000000000000000d55a86f00e7098700d55f9fd355ccafe0000000000000000000d365473fbefb19800d3823bf8db382400000000000000000000cd4aa5bca8d519a00cf575d20985eb6100d98f2ffc39c498c00d7374ee932ff2a800d94ba37f4a2368000d5f851d25fcc46d00d7f69b014c1171400d563237498a92ad00d74c0566ef12fe100d395428524b721000d53c1f74b2947d900cfe6ae4afe1802b00cd5a8534cda0b6100c5f1f1a8e0602fd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨542,81802,0xd31af0c219d35a8000000000000000000000000000000000000d10b100ebdb0d8a000000000000000000000000000000000000cb1b608a72f4aa900d96a54d2b36da3600d52a3d745bad50c00d917aa558b5cfe300d3c0d0a6fa4c31900d78476de986fb2c00d31eb02c4000f7600d5ccaa2c3d2e86a00d11e943b2961f6f00d377954ae9233ea00cd021b75817b84200cb8a9835b16cc0500c31d042fc3b8ec9000000000000000000000000000000000000d31991e0ac98bf2000000000000000000000000000000000000d108b437fe6e6cd000000000000000000000000000000000000cb0e5a7f5ddfe9a00d7893e8de4e418300d5296b29b7296cc00d730eb30b51d05600d3bf4a67f91dd6b00d5a90070f67e28200d31d4fdef46384400d3fad5cf85abb9300d11c2fb6e8161ec00d19f9284ec3df0b00cbf6659f9ce83ba00c9a5b7129813e4500c1ef4a6cc014ab1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨499,85935,0xd544e14917ec93b00d1df0b556dbcaaa00d3de0b17151066100d153a60ed493e6b00d3372fa49860b2b00cf8dde19488e84400d152c28f5f7e98900cd5ac40418b8e2800cddedcb6067187100c7b0c43ac41c9b900c5d6518edd6848b00bdbdbdf1520272b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨388,89654,0xcbd0a8a795c429200cbdebcdea25caa500cbe7fc03d7c9c1c00c92ce7dbcd146eb00c95df0c5f907b4c00c979e140bd5e4af68c15b4cc383de1ec00c395999d401bf6100c50dc87296b8e7100d3aa81ca656494000cf529b45c9ec81f00d3294042faf19af00cdc7759df4d145f00d1687a8777a384000cbee48bc3b72ad200cf62f041c20e72400c98b9bf5beaf0fe00cba9573d5feecf100c536c6f240c23d900c37af38fb53ff9100bb359a21d31be2900cbd469648e0b81600cbe27d9b9aa402800cbebbcc0d01119f00c93066eadcc795800c9616fd508badba00c97d604fcd1171e68c16fe7e9acb1b8200c39c92db4c35ccb00c51145119cc5d2600d361ffb3af67fac00cf54e7690baaa2d00d1f07421e4245df00cdca9a9ffa02cd800d12e94d1f5f51e400cbf2097933ba05500cf2cfa45de7bf4100c98f1b04ce6236b00cb7113fde62d6ef00c53a439146cf29000c3455c0e77377df00bb4005703597341⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨462,92404,0xc9193f5e40208e200c9214e3cd8234500000000000000000000c57959eed9e566b00c5b22f59ff5eae00000000000000000000bf1cb2dd814144a00c114f7b0316b43f00d112750cc1d1f6d00cbae7625351a2d000cf7346a2df6271200cb18aa94b892b0f00cdb52060a1228aa00c926e9d6601dbd700cbaa3e55c1aae9000c5d80beff56d49200c9143f6a37f43ee00c186c5c1225ff8700bffada1ba9e5b5f00b78de55f281002e0000000000000000000c91dd847ecb8a5800c925f2424b5aef40000000000000000000c5815b85fa3876d00c5ba78b2fdd4b670000000000000000000bf2bae0144d181800c11d9868bbf0fbe00cfc89216491f17100cbb4891d18b57e900cf36bc0ec9f91b700cb1cc09f183c3c500cd6f7a93ab273eb00c92b956d455ecbc00cb692771e82ae2800c5e082d1cfe125c00c7da1e2c6b18d0c00c1900ebe0d4dec600bfb4c634093eae200b78de8c5f45e587⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨553,93572,0xc5599805a8ffc43000000000000000000000000000000000000c1f5d9b11ba6adc000000000000000000000000000000000000bbe0eaae66510ad00cd4f96fb31d5a6700c905ce5d909cea600cbc117dd58898ef00c75207c9d6f889a00cb067fbea8920d000c56139d2de5f1bf00c9007ea1261593700c318ecf13f35e8d00c5518343bca02c000bda32dd60f7acb200bd32cf4aa13821c00b3b1c46520e5296000000000000000000000000000000000000c56ad1fa30c9db1000000000000000000000000000000000000c30aad394324f8f000000000000000000000000000000000000bd11bbf157e0e0a00cfeaaf72294db4300c9113456763e6f600cf48529a6a4250d00c76126489246a8e00cd7fd0a875da0cc00c5728abbd8c821500cb770926ffff6c200c328fb36c0ee5fc00c7ed7f3dfabcf2800bdc7266a92792e000bfc09ab7ceda62c00b3e6650709f098e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1224,94027,0xcd26cf4df198dc600c55214c11225f9200cb887a23221aa0900c3b3ca06e79bbac00c9c7385f34f4b1900c1c6db276974bfe00c7b4f8a976cc0bd00bf624bcc6ed5b4b00c511089fae5b63b00b9e264669b8663900bbe62e730dbc5b400b11d7b51a9091b5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨705,106559,0xbf7b0a97bed5c6a00bf880ec83cc023800bf909b44d55790c00bbadf846e4fd1f500bbf300337f0544600bd0d2ab614099aa68b50e49bc928567d00b713660fb122b1000b76b0a94bfd3aeb00c9325688f32e99100c38dea49e7ae83a00c767c071f3f058a00c1c1a1126e7b80000c56da2c5285f3be00bf966e452cbf52900c3326820bc8f3b000bd19a57ea099b8b00bf4b144821ad86800b7a0adeaf9b1dc900b7307361f627af800ad9daaa5acdb03b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨285,105447,0xbbbd94d8484bc7d00bbcb4ff4a0fac1d0000000000000000000b90f4b5154e25d400b9378dd7927ab800000000000000000000b191c0ae2339c3700b37187565e9819700c559a94a434854500bfbb6a2b214597c00c39a698b17b530100bdfb6bbbfccaecd00c1a8b95e5ddcf8000bbd4e295163228600bf71274a64ec46700b9525dd17e86f5600bbb607c882ef24d00b5042a1ad5b8da700b37da7ff916ae4300a9da1e3d8ee758f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨339,104552,0xb910bae41711965000000000000000000000000000000000000b5694f8863169f7000000000000000000000000000000000000af42182cf7ed58300c190c4e5e748b2c00bd00361fad6c80600bfe0a8f7ec44f6000bb28ad8fd51ca0000bdf8e26f1e4763700b916f7a34c3aa3b00bbbea76f81dcdae00b594044dfb9d44700b90c829379aec0700b1131fbbbb8ed3900afb65831d3b405600a5f66e86de022fa⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨425,104275,0xbddf1b5df857c6500b93024f52d3c75b00bd1fc3c6ba4d90f00b7608c691ee5bee00bb2da7516eb08cb00b54986ec9a4d0ad00b9065e85ae9682000b1c6f01cc16681500b5295b7e75245c900abfecbcbc803bce00abce3d32300650200a1d2f8a2208ce62⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨304,105231,0xb1614de52e18acb00b16cf7066728c2700b1749f92a76dd8700ad8b3dae6c93c7b00adcb926e3b1611000adf03a19671901e68a5aa0c47ae7b1ea00a7dd46c4334f74c00a93db2d00dd6a7500bb2161e20bcc46c00b56a4ddd8c5926300b9575b821bfa4d300b39db30c43c530800b7606323779c76c00b179d747ef00d4800b52775c56b3831200af03be51c6562ee00b13741f11b89beb00a96e1583135d5e700a900b47a4396cb0009f402ce66bf7790⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨269,106128,0xada16bcd2f31de300adae0a2653ff1920000000000000000000a9ee9027e5b1e6600ab1c94eaa4f89f60000000000000000000a357f598b6cf58800a5421b689be523b00b7556ee55232f9b00b1a6dc1d293b11c00b59255fa24d4ffe00afe00dd2376dfec00b39c6f770c95a3b00adb6d4f516ff10f00b1607ee0e10d65100ab356e0b9a2603700ad9563dcae4df2300a5c84b5ba9493d000a54d95f3b068177009b8f1a37261f504⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨298,106231,0xa9fdade1c9d7771000000000000000000000000000000000000a748122d3489ba4000000000000000000000000000000000000a11a29a2d6ab2fa00b3941ca9c11dbb600adf10ef0e8a3f0600b1dc992e749cff700ad1ad2dce36c18700afeb4fc3235e09200ab04a256d0c291a00ada8b65b655e5a900a76f6e3d1b4c1fe00a9efc4fa2972e5e00a1e3f7b31c9292000a193cf2e1eecf330097baef30aba53d5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨389,106367,0xafe4f2c531f000300ab27f7bb91c644800af1d6b8f8c5bad900a95006bd709c39900ad24d03cda026fa00a7331ce75f2587d00a9f18c237dc910f00a39d709b379e23100a7130bd1e559934009dc6b3589ddf809009dafd0a935d84420093a95f909dba2a5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨266,107419,0xa349e589d2bc96e00a354c39f4a2bb5c00a35be6d0b93a8ea009f6aa6e00c9386e009fa51d6508f1889009fc66d1cffeed2868978efdd9e45e6490099b35d0b3959e3b009b200f430fa78a400ad24cfbd6a584d000a760ac18508ddac00ab545ba3a4f491f00a58a6e75c10f77700a956173a372240400a360c3ab74a216000a718f177c6de957009fdb907f6aac01500a322de1928ccbec009b4b21a824690840099ef668ce107cff00912ec6560ccee33⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨233,108225,0x9f87fa693120071009f93c0ba006536c00000000000000000009bcae8062d5fb16009d077d60941cb2800000000000000000009548e9c0b281c6700972c17a5ec21de700a959595721c51a200a39c01c9f74edf900a78f33eb0d1c5e700a1caddab7ccba9700a591a6527630014009f9bf4f3c45317100a3516a82defc12e009d1e28d1348bcfe009f7f492d66161660097a48876e6112fe009748ddef41fd9f3008d824fd81c727f6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨264,108156,0x9be2a3100907ae900000000000000000000000000000000000099341f2834dc45800000000000000000000000000000000000093118393740efb500a59988fb713da59009fe5f89ad0c2ef300a3daa8684d0d459009f0fd2a86af3b2a00a1e16de548f099f009bed7d6c7de7505009f9a68c5abaf7f20099583b3400ff128009bdb7fc4812d1d80093c98cdc98e2b620093940947d72a12e0089b4f544e2fe5dd⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108108,0xa1eda9406c81044009d2318c6a14761700a11e10427e5d228009b458d2bf738ba4009f21726f0cf990a009925f1dbf2fc1b7009be6adbb131db45009589afede87635600990ca9ff7f6cb6e008fbc1557abc0fc0008fb85b340512b7400858eb63b2fc2cf3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108699,0x95361b7505d95f300954010b6c6dceec009546b5f5b7c21b800915272edaba614600918824ac15127e30091a67f6cdb4fc800089029ad7e872b2d008b812a572eb71e6008d00adb8e18fcb3009f2081ce329943d009952ee1fba7109b009d4aef714a3fb270097761d2518e65a1009b48b24d4074d7f00954b1c94004b33500990affdd5fb77c80091b992f73751b9e0095113e92200de07008d2954c55515d5c008b1e3385451d332007d8ad5da2019d09⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109298,0x91552d04b5c872000915ff779f19538300000000000000000008d7b27aa363a473008db98e3b79cef7f000000000000000000083b76a5a004be6000878dcc1b6659558009b3cd0696380f27009572dcc9155795f009969984be96037200939798062893d3c009766631bef7cd9200916760dc3933741009526912a8026d32008de27d633090aa500913d2fc11b32d1f00893443e164734d00083288488a4d91160075bea32dff1921d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109486,0x8d7a2e15ae0398700000000000000000000000000000000000089b39b6ad0eced50000000000000000000000000000000000007fb71fbbd8a2194009758df16762760100919362da2976fc3009588cf9eb2060c4008fba6709c0595710093840d7d3397996008d83922b2440fe500913bdae6c44fa480089f34ac315bda33008d462c015a9a9420083d051449fb13500079ba368b8390e1f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110235,0x9372a225e5925b4008db046444e00f320091a1da91ba0c26c008bd3d8bdbd88dc8008f93badf056b8e300898be8f579a5365008d375471d7a0aaa0085c3165dd7651360089109de0c1a4e65007bfe578bbf818bd0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112585,0x8544e96e5ae0d75008557378a949a20700856194d50854aee007fc3d41bc79900e00812ec294eb9ea8d00815497bc5ff51ae00733b4cc7faf1319007781907f8e0ebe6007907e9e9d2d3219008f7db28abc1bd720089b9342502d122c008da20bc9aacd6090087cc76a5be9c941008b7dafe1fdbe400008568a4bb0f58ecc008906be33bd52a5800816c7e59812f747008341b30a7a25993007931f759a03a8770000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115861,0x81195b5e6b410a5008128c8fce50f89a00000000000000000007b61876810377b8007bee8579248c28100000000000000000006ddafe9a6db1b9900738d94feb6087d2008b6a6826c235b3100859dc15eb129016008980481d9abf2e40083a025ee387e1dd00874fe345b8199d400813301d8629e4a90083bbaa5bfac3a75007d22a8cb318979f007f242c79d9a853d00753b80b765311b20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118542,0x7be393826571a8000000000000000000000000000000000000077480977ecfea1f00000000000000000000000000000000000069e9ccae4768280008741a8d24fe013100816b93b64a0391500854cee9ea164ca4007f6417dd980871d00831aa3d301ce6ac007bf9d8209203b33007f6ca9db27a6b200077c0d7fdc141aa10079fd5ea061c7cbd006fdb4cd7c4dfddc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120576,0x83101915d845a9b007d313fcca5e9a5a00811469f2c7482bf007b24b0b897ad912007dc92b5adefe9040077903e1515191ef007b1b861ad2f6891007331e264085341f00757c84477ca9bc1006724c5a50696ac10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1244928713451109370107467745528237653178521692089956739314512846

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
