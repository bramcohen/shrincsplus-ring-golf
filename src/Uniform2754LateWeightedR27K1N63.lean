import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,63,27⟩
def factors := Factors.ofNum 4272 5185 4438

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d345afa23d4f15e00d345afa23d4f15e00d345afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨51,65538,0xd5d1ae71d4c94f700d5d26cd549356900000000000000000000d72d4bef75c8fe700d72fdffb7abfb790000000000000000000d74ed63984d398a00d762a60f0199dbb00d90f4017fb7ee2a00d50798498e3392a00d96a0e50494c5f800d55ffaf57ccb41600d9e2bee6f1f690f00d5d2ee8b266b8c200db40fa685d68bff00d73182d3105d8bb00dba2ec8853054c300d76ec6102db36bd00dbbf1368347c3ec00d1ee5d9d9b5dd8d0000000000000000000d7223443a6e6d3f00d722acc489aedf90000000000000000000d7773edc598d4cc00d77a8264d095de80000000000000000000d79f842bc44a68600d7b89872f38d21a00d5769da9fc82f4500d548bcccc498d0c00d5f3fb1d6335ae700d5b6dcaac6a767d00d74d2e479ecced700d722feddad5a0b700d7ba78a4acc01ee00d77c9497d76af8d00d91ed61e912612f00d7c7f1b66f703da00d91e7cf87042a8500d30baf93084bc32⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨65,65538,0xd7339d9fb570e9f000000000000000000000000000000000000d713b508850a01d000000000000000000000000000000000000d50fab45c0f7b6500db3142abcf3dd9200d7189e4756b34d800db4be4bcbc5408e00d72f24b47c7bb3f00db5afad68bf276800d73491da7f9f43300db50b22b8f47e5200d718007e10fddea00db099d998cfdf7b00d53a67d0b92c7f100d7278e0bbbd724f00cf5c85781d6a0b3000000000000000000000000000000000000d77f5ac64abdb93000000000000000000000000000000000000d75727c1fb285af000000000000000000000000000000000000d54ea1d7528c1bb00d7aaa75bf48519b00d75dfb6cfd4a31d00d7d0800e2a07f4100d779fd6da1494d500d7e65c823bb4b1c00d7808feff64d05000d7d90fa10c3308d00d75c978777a1bdb00d774837aa27bd9000d584bb22fd5e6d000d38a727ca4b489100cfa37656ed3f3c3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,68927,0xd7c393dab6db90000d75ff3f19d557dd00d7a4075404a66c200d74197bd23d22bb00d76c60e836b6de500d7085940d9f529b00d71ad01e6523e3600d56d37450ff27c900d5508c5253731d700d328951d5a717e600cffc27de3e82a0700cb615d702ee1e9c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨341,75989,0xd3fc57dfd253c0a00d502d9482ff3ce800d505eba9f00e7a800d3035bfc9ea0eff00d31d2e6493c884a00d32be4e97e403d800cbcb8689aba7c7000cf1c096150fa81200cf77d8897a3ab2200db0b2be21072db300d5c3f3319af4c7b00d9bdf7b8c40429c00d5718d7124a7e7f00d954a12931e503400d508036ba5c7f7700d7c682dd0426f5900d3353b029665d1100d5bd0a70ee897ce00cfb008aa25c679700cf8432caf65442f00c70487d5e7e1c6c00d3f909aaaadcba900d501322d9c384b800d504448f5c52f7700d3012f77b9ed27300d31b01dfaf14bbe00d329b864998c74d00cbbac83016051f800cf17d9caeb91d7400cf73a8f314d208300d77b8f03397b28800d5c15627f097d1a00d73dfe5992ab62b00d56f62182de74ec00d5e73990ca98fa100d5065c51120c74700d54690ffa1c9fde00d3330e7db1b208600d340f8abf6fcf9a00cfabd913c05dcf800cd05c2e09b869f700c5edb8296f55c28⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨491,81016,0xd1b22dcb64496ac00d1b9d74266976160000000000000000000cf9aa23cb897dba00cfc0a6df785464c0000000000000000000c9726b46b6a37ac00cb7b8fc44ccac2a00d90eb69a501884d00d3bf2e51447787a00d7a6eb79f64bed300d35525c43cad42200d72b77f76cd24f700d1bf23a506b769200d56fbd02509bdd000cfd9b91dd76a60f00d3445ec9e9f02f900cd0c587a256134200cb6fffc4b9442f400c3428d18639c2820000000000000000000d1abbddd9c2fcde00d1b35d8bda3eb200000000000000000000cf924f398f5d25600cfb8273e826e9bd0000000000000000000c953d434811002a00cb6afa2a00b940f00d5824b2d1d48db000d3b9b023edbaf5600d52f08848e64fea00d350bcf8375394100d3ae6e4757cf48200d1b8a343ff4f8ae00d3098848477339200cfd11d2d043c31000cfd66d99c64305d00cd03a8ac81426ca00c9020ce4305e68400c30b5eefcd0cf74⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,84569,0xcf4e388f85f9718000000000000000000000000000000000000cd2db2bd1a23550000000000000000000000000000000000000c7402f4a6fb419400d5d3f3b8ce8fc9400d17c47818cfa8b100d55d6cc7fc2c83700d114763cbb7ef6600d3d3f71e72fd63d00cf5329b9967a16600d30b7b66343fcc200cd45ca7657a238700cfa594968014a0d00c91f30cdf1685b900c7c6caa7aeb080300bf4da9b76a7fd44000000000000000000000000000000000000cf45390c39899b4000000000000000000000000000000000000cd22681ced8c6b5000000000000000000000000000000000000c71ad279e6e28e200d34edaea79570cd00d174556855f909c00d1f6742b336de1b00d10e2ca420211ee00d1519383e44aef500cf4a1b4989ef0f500cf8411a3fbfeccf00cd3a399d5838de000cd33aeb581950d400c90a57230903f5d00c540f8c5e7cd62e00bf0bb3c2aefc85a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨434,87631,0xd102b912a916f7400cf17a209df6c83100cf75deb95b004e500cd84473153a14c800cddd5407951797900cbbb3b3011afe6700cbfe48dda15d00300c9774c164ff703900c964b980a87a2d300c3c75c95abe9a9100c171377764d67c600b9bfde591e690b0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨296,90713,0xc7fc884a510d42e00c9061bb92fed9c700c90b423e4c5d74d00c544554a7811d8400c579670bf33888d00c597a40665089e27cbd7147d599f2b8900bfaf6c20be57dce00c11e30ff9c129b400cfe32a9d3a1736b00cb7dad6fd59434900cf4cabd32db3ed700c9fad4ff7c618c300cd8dd9fa5a748fb00c90ec48acbeed4500cb8201e52aae9d000c5aad42c172ed0d00c7c73c2a665b68300c149536cb073bfd00bf904626ba8955400b74b48ecf78aca000c7fdca3b607067d00c906bcb1b79f2ef00c90be336d40f07500c5457b71932500d00c57a8d330e4bb1700c598ca2d801bc6c7cbd780e9a75e082300bfb1a7da43a9f2000c11f4edc5ebba5c00cf36fc7b40425af00cb7e795c8701a2b00cdaee602097947d00c9fbe79496c208d00cd02ff8895b12eb00c90f658353a066c00c9fbc5ae1acd8d700c5abfa533241f9700c732871964663b500c14a7149731cca600bf0aabb0be4e83d00b74e8e46b14ba24⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨373,93063,0xc531e02b54ac99d00c53abf49f68fc200000000000000000000c1970c496ed492f00c1d4738148811750000000000000000000bb43e23abdbb65700bd2bbdea53f40d200cd30a3d4318ab6e00c7dc4cd096338f100cb9920bc482534f00c7342e5db27dc0e00c9ddc6d5a36215b00c540ec358c88a8c00c7ce069ea33ccd100c1fd5c417f711e500c5290066a8ad3b000bda3ed3101f5fe100bd21ce7152e354100b3cc1f396a94c2c0000000000000000000c5398d0de78596f00c5426fe57b208ec0000000000000000000c1a4907f671b01700c1e20f4c56d19dd0000000000000000000bb567bf7c54432200bd3a1f26b0d4c8d00cf59231b7ec0af900c7e6c28b750230400cdcf83de4f9c67400c73b02f653845cc00cd0ea5161ce11bd00c5489f5a4d2237a00cb05b8f7f4effd200c3058381bc6d6dc00c7507bbc4e4982600bdb2845099915ba00bf4854ead3701c600b3c6a89895c7c8a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨810,93961,0xc177a83eebb1955000000000000000000000000000000000000bf105293c95bb16000000000000000000000000000000000000b912fddb5dd649300c970c187b8e9fef00c51f1f7d97f6e7200c7eb703d0f8a67f00c3711fba67f47da00c71e044a5947a8b00c180001acbce88b00c5168178f8e9e8500bf30b7fae9968c500c16e8fcae7d491a00b9ccfee2b63c34c00b9633b8fff21e1800afddfadf6531002000000000000000000000000000000000000c18b447442a4f9c000000000000000000000000000000000000bf23554ccdde5f8000000000000000000000000000000000000b93d1f075bf8dc400cba1c6c1cbb6da200c52baf2e4c6553800cb16624056c1a2f00c382006e04d3dbb00c94409cc5b75f7200c193bcbf8bedfa800c73b875f15c0c0600bf441b2f3bc08bb00c39f4a5858f60b700b9fe9c0bc0cb40b00bb927492fb845a700b137ae35b2f970c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨901,94207,0xc7f471384f42fb100c16fdacd29994ad00c74c90c5fa5461300bfd9d8c32cae82700c5816083d7f522900bdeefb3e5f4d0f100c37268286cdd7e600bb8422a2960540400bfd3176cd319bd800b7119146d0ee91d00b7ae616ae69f1fc00ad4df6ca5dcebf0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨530,99530,0xbb3ea55dd1ff62700bb4894f19b6fbff00bb4f1b7e1a7750c00b78ebfd927c9cf300b7ca73bf90e266c00b7ec784e5830e807cb11a9505cec0e2000b31bc5513b3e9b600b374182572e950700c3a0e279b68c8b800bf1cf9210181fb000c306240a8fbb3a600bd59a1106a3e76d00c11f60a40c1f58000bb538da055d06c700bf050b0e21c623000b9010738e524d6d00bb374f890e12b2300b3aa26296b95f1200b349761f2c36e5d00a9ec0ff1f36f673⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100441,0xb79083614c302d600b79bac1ab9266b90000000000000000000b509b137b4c811800b52d96de25b001c0000000000000000000adb635fe7358a5a00af8c85f9430922100c1065173546708e00bb60ba118a76de200bf478af545c4ab500b9a97e98a728abc00bd6714ede3ff6c100b7a370f8418aca500bb4c9d701c85a2400b545765b5a2481600b7ab37ab018986d00b112d5c4db4e93400afb0845cd3320b100a72e9afcc13a5f7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨371,100532,0xb5031ece167c3cc000000000000000000000000000000000000b1711b39d49be09000000000000000000000000000000000000ab72b4ed5e1cf4d00bd4a953e5a9b8aa00b7b8f19eab0d85f00bb9d18b809165b700b70a8ab75f2eac300b9c7076fb803bf200b5087de57ee4fb800b7a8af6554d3c0100b198652ea54dc9300b5114128b89edb800ad3217e093ba6be00ad09d4160dc62b300a3533e79384ea65⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨448,100810,0xb9a6c0ba50114f800b5171e9af275d3a00b90722999d5da6200b34fec6c671b40a00b71f9e00ebfb42b00b1497320f88902c00b506c6a56180e8400ade4df8ec9ad8fa00b13eb7a0aa0093200a9318780025f82d00a92f3cc90e965a7009f550f8fd73df8a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,102017,0xad75debab8c3a8700ad8187289f01d0d00ad892f3f18fd98d00a9c1410f848aca300ab02e8bbfd630bd00ab16714bb03dd4d7ca32309a7d050abb00a52dab87333e67400a58c3fb0a4eac7700b70edcf96ce254a00b1601ebcfd8371600b54c3b154321a5600afa0803353193e100b362e48f8cc06ba00ad8e66a4236069b00b138aa0fc76ed6200ab22d678f9c82d700ad6395d5879a95700a5c621bc0edbb7f00a567976aa254a4e009bfb97a13300a8f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨282,102991,0xa9d1405ba3b806400a9de583017857b00000000000000000000a728e35d80b551600a751c3eb2c60c7e00000000000000000009fe46a67011869800a1ad1928ddf6a2100b35152865fde63a00adb19821e92939b00b19a88c8648c91300abfd75d36d6c43e00afb5ada50ab31a100a9e775bf99df49800ad88a85000b4a2400a76cf5fc02111a700a9e4e9d1fda0db900a32856a10f4ce0f00a1ebf087c05a03500994a9559fac7799⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103122,0xa72abbfd8558dc0000000000000000000000000000000000000a39c85fd20051b40000000000000000000000000000000000009d9ef3d5ab2190600afa510b5c758e4500ab0ca362fa3023800af005e3c4fbcf1f00a93c4e11cd9e12d00ad12c1270da008d00a730fff91511e2b00a9f2416d2bcf19200a3c8f98aab6f1bc00a73775b5365f841009f4fbccbdfcee73009f33008ca5bc2d800957b1be00bd3ffb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103296,0xad0abbcc99c47cd00a751500b974ebcc00ab440d0dc58ac5300a58c18ac384cdc300a9598c06b35373900a37add335bf1b3400a734388d2f8c05d00a1107b8e9ad680f00a36ed4d273c0f47009b586dc68e695b1009b6320e9b0185ca00916949367da5c7f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103988,0x9fb314aba6354cc009fbfea6563371a3009fc87b1fc425984009d078f0f0fff458009d2cb8e5b07b9ec009d41bb44445e31500954ef800311558300976dee2e61508160097d15af5ebafd6e00a94e931972e03f700a3a5f83367eaf6d00a792c2cf0a92f8500a1e9e032d628f9200a5a713948fce6e0009fce27379f321b800a36fadbab3b29ce009d4eef4f746ff68009fa21bbea8ee0fd00990835226f21c480097885abbf9a5da7008f0d959c3c0d1f9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104245,0x9d0553c928793d6009d0cad5434ac77100000000000000000009949c727803f24000997733d4c7de2c3000000000000000000091a05f1fcf861f00093c2b333b61472a00a58cc70af05d085009ff3182ff82edb800a3dc6e24af27021009f2151e796df07200a1f5b4e2551052e009d11b72aae3cde2009fbcca0514d9adc009994f05e4801e42009d0e7f1665a01a200953c4238311e5940093630dd3400363a00870a0528504ebb4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104070,0x9933da1f8ca79170000000000000000000000000000000000009594a8aa6d35bab0000000000000000000000000000000000008dcccecdc07762900a1c72aa5e5c2efb009d1e22c692c7dfd00a111ceadeeba29a009b4ca1f0e8f0e7d009f2108c462c0a4c00993aad51745df27009d001b9252511230095c598719ce55e900992ddd03694ca48009112f9ad147584b008b7d219617dda77007f6e9a77dc4e375⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104453,0x9f03c05c1d98e1d0099460e4e7b5cdf9009d363fbed28350500977753521be7b0f009b419960473b592009558f5f7f5b928500990fca939af28c10091c0544699c445a009515beada13bb43008b0ef531c87d2f60083545638c5cfddc00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106415,0x9135b981e10cf37009145ac9155437f200914eb468e43843c008d079738fd8d587008d53f7767388e2a008d799165a76edce00814ece87c413a1a0085996b1a74432120087183dcd9b29032009b1dd6d5eab4e13009564031ecb6df4300994cb6c888bce2c00938ccc492da69820097481178a8362d2009154dba6e8c2c220093f7b35ffa7f5cf008d9152994463a7b008f90d1bded5525c008744e545620eea60000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109114,0x8d27c364edaeb2c008d35e6a4e4f9a97000000000000000000087eaadcdcbc0df900893eabad169e47a00000000000000000007bf8619c43450d00081a62def7285d7100972410e5ca8b93e009167eaa698004d000954ab2ff5cd4771008f84f2aea9ae57600933b0272dea7d2e008d3f47f5e0aea9f008fd7da2b6011add00896bde00764bb9d008b981d6c9327f1100834f05adbc545b10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111013,0x891b823781f74680000000000000000000000000000000000008501f0d40104d7300000000000000000000000000000000000079040d15dac174d00931a5a9b9d30a2f008d596009128c18800913a375437ef04f008b6e81e981a874a008f25ef5907b1c1a00892662d8496c166008bb4196edf39e26008544052cd5abc6200878683354296409007df8b4b0c4fbb200000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112286,0x8f07e860b310e7c008941385a12cf5bf008d21fce13cd2fdf008750058f651ce7c008b0a33ff75c3bf90085067a5c0206aa200877d0d261d337da0081010909cc1459100833648e89a87c85007536e2985faf3fa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 21145344963491366644116299731688920964424140622137318361474380007

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
