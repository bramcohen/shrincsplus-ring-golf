import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,54,29⟩
def factors := Factors.ofNum 4297 5341 4484

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34f7c238a8bdf9000000000000000000000000000000000000d54f7c238a8bdf9000000000000000000000000000000000000d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨65,65538,0xd57d7fc8bda81eb00d54f85ae9583b2e00d5fd261ef80363e00d5bfe5986ec543d00d753394e4bb8aca00d728e95053aca3500d7c23580ef77add00d783ffe9b6a679600d92334c74a6415300d7cf4937cc0b82900d91f3659b92dbd800d1c2dbdce3b33a3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨54,65538,0xd77ae408cc9e0e500d77d8473ad89b5900d77f3e1391dbec500d73d24561f4018700d74adbbb821ffa000d752ac7a5f0a26800d1d4841554448ca00d3f27e05b19b35400d540f3ef3e61f8700db8022a5226a00300d760f44c48060b200dba08225ac42f1600d77c18d2f30a0de00dbb120bc2a7a71800d7806af3caada7400db9f64e1656034800d757a2145397bb700db3c852b653382400d56cd68642f2c5c00d5d8f626126058b00cd59b45c89c2c5900d77751d4a905e8600d779f23f89f18fa00d77babdf6e43c6700d739b532ad3196100d7476c98101177c00d74f3d56ecfba4300d1bf49d3744d51200d3e7e0e4c19f97900d53ba55ec66429a00d9148d93d0e59ad00d75dda79e68abf000d92c489cf0894f600d778b2015fc183c00d938c8ffbc0b72700d77cd8bfa71581500d92cc83b935b2c600d75432f0e18939100d7ca0ec44653adc00d56787f5caf4f6e00d343e020fce689200cd46f07805216ee⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨59,69344,0xd5f8e35cb907cf100d5fdc52298025ce0000000000000000000d53a058cc7e585100d54b4f2fb65a3e40000000000000000000cfa9aa7f8e576af00d17511f58ac285700db9084f8932c82800d75e5154860067700db707b28e1202c300d73d2f976ded8af00db3a8e0c518725300d7008f1d245a42a00d9da44c67f2f7bf00d55687e1629e21b00d908df2b641a5c100d1f4f5d7523a93f00d1e23b391e996ec00c9a942cfe772e260000000000000000000d5ed138b68ad8af00d5f1eabf3ee65470000000000000000000d52f84ba9c0d2c700d540ab1ffaae2b00000000000000000000cf6a8858e032fba00d153de6c35dd67600d9233b27254b78500d757b6c73a4ada100d90cc5226f2ed0000d736ceaf58adb4b00d7cc42ffc3eb0c800d5f53ca3553b7f200d75c7f37ba0f05800d54bcd74e47a9c500d58619aadeedc4100d1d2c233fdc0a7a00cf5a6a210cc82d900c92690f7f3f6e6c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,77019,0xd3e9be02c62ec97000000000000000000000000000000000000d3073c92aaf110c000000000000000000000000000000000000cd8db21d8e36ec700db03f3abd4b382500d5b66ec0915687f00d9acd6e56c0ef3d00d561be3cfeaa55000d942222c598df8d00d3eeb06951b108000d7a31ccfdd30fb700d3156e1a8a3e34b00d5852b0ba459c7100cf354de4404fdfc00cf37654ea0cd42900c5dcd487952d96c000000000000000000000000000000000000d3d0fe93b1adedf000000000000000000000000000000000000d1e6afd4261652b000000000000000000000000000000000000cd33c5c30537ff900d77cb23539e9b6900d5a6f3c1bf1209200d73b4e5b8cf0d0200d553866b1c56e0700d5db4ea2d0e85bf00d3d5d70edd7e9c300d536cd9b590e21000d30138666ad720e00d321b64a871a6e900cf0471f7a43030a00cbc59e29b280f8c00c537a2c3d3b1358⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨189,82763,0xd570a6a5f08605600d3831a4e86a3d6700d51c5110406472600d31e41a5978d80b00d38949ca75e52f100d16261c7112936600d1d01a52259a58e00cf4ce6a141ca3a900cf7743e2e8d23ba00c9e986822d6fd2900c7f92c79379d3c500c120351bc2e867b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨342,87317,0xcdb86bc5105775500cdc4f60e4c8c38800cdcd327adc8ab4e00cb312ff48c63f1300cb6042f6f9d073a00cb7b15772dd5b2e6ac356003025cfe6300c5bb425470188be00c72965c7e09160e00d5725d7be779b0800d129154da05ab8500d5098312151c93800cf9c11e1007525e00d34dc862afc473200cdd2ceef647b7c400d1586c281e9c26900cb8c1ab362b98d600cdbebcc1e8c5ddb00c757c4abcd5f53b00c59ed8485cd572700bd45124e111d15d00cdb97c65926d56600cdc606aecea219900cdce431b5ea095f00cb323ca7cf7781300cb614faa3ce403c00cb7c222a70e94306ac35d3a85dc5d44600c5bda1ed7c533c400c72a959466aeb9000d3e37b50472334000d129b0eeb857eba00d35c9a831a63f3d00cf9ced8fcb6290c00d1b8595b83343b200cdd3df8fe6915d500cfca91b98f22d5000cb8d2766a5cd1d700cd2f08bd53dde7300c758f478537cabe00c50b26bbcb9659c00bd493b730059d19⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨423,90554,0xcb15e0fb0ecbd2800cb1d5cf77a133580000000000000000000c788c5eadd12ec700c7c0a466ecc338a0000000000000000000c117d430455219c00c324b6d9015fd1400d1fa4cee9691d8900cd903a0b10b55c600d15e0052275173400cd0b48d5339cb7200cfa7e539a4ee6e700cb2291327288a0100cdac6940e9e665600c7e5d1e5f76899b00cb239b3071d7a0900c3a3fb0f99b346c00c1fae71fc655e1600b9897700e7e71240000000000000000000cb171f6f1b6b76300cb1e9e927fdcbfc0000000000000000000c78abe366fa580300c7c2b23d34868520000000000000000000c117ea83f7b4fda00c326327c84591ca00d14b5111c7d217200cd91e6ac4dea2cd00cfccc729332b3f700cd0c69abf7bc98200cf1831928d0fc6c00cb23d4f34168ccb00cd1d3994b4b809200c7e7ed67aebcd4f00c988814cef82d9800c3a5aff7ee14aab00c155fabe205de4400b972e7aa44de85c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨464,92122,0xc75e1dc2bb5f4bb000000000000000000000000000000000000c505980e54623a4000000000000000000000000000000000000bdd3c366f13f4d000cf43adf319305ba00c9fc2604c16719400cdb85dcaf7c499f00c94e0069ba64e9a00cd06b6653e0d65c00c76577a07f11a1500cb069e55f81d20300c523a3eedb7174c00c760db1442e9c3000bfb0a840c1cd6ce00bf2947f4c9a601f00b5a04efcc01440d000000000000000000000000000000000000c76036e9600d4b6000000000000000000000000000000000000c5070df760a3460000000000000000000000000000000000000bdd0f77a3a8e1c100cda823bed1d4fd900c9ff4660e8a3c1900cd2233b82af131a00c95007a814f3c5700cb5b9341ee3d3c500c767970c1abba7100c95dbb0b929e2c500c5252e67678925a00c5da5b3957606ed00bfb0e423168326700bd92ac0f791235200b57bbc24e6c0219⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨553,93056,0xcdcdb776dc0612500c74095fca94275700cd3693f863c8c3a00c5a023cb2010fcd00cb6c5f099839b9700c3b3bf00866c02700c960f5a2fd4c4f800c14e34de162977a00c5b706020cd2d5000bb82b05870b389f00bd67e25e5ddd67100b16fb024559f649⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨768,94306,0xbfced54be3f25c900bfde40a58bc681300bfe86127441c31800bd1a96b007e7df800bd49d8f5db61c6300bd64c66421e7c0b00b5602def6a5cd9d00b772809e66a1bdd00b7ea346678380e100c7ed57b9dbe38bb00c37f8cc13583f0c00c7466be2441cf6a00c1e83669053613300c574de448d503d500bfef47692d4c85900c359d5c87b4bb2b00bd75dcb711f21fa00bf8a6e9c0c4071200b919bb5325ff1c700b764854a1df64cf00af225cf95d8aa7300bfced54be3f25c900bfde40a58bc681300bfe86127441c31800bd1a96b007e7df800bd49d8f5db61c6300bd64c66421e7c0b00b5602def6a5cd9d00b772809e66a1bdd00b7ea346678380e100c7ed57b9dbe38bb00c37f8cc13583f0c00c7466be2441cf6a00c1e83669053613300c574de448d503d500bfef47692d4c85900c359d5c87b4bb2b00bd75dcb711f21fa00bf8a6e9c0c4071200b919bb5325ff1c700b764854a1df64cf00af225cf95d8aa73⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,95214,0xbd0bd9a311e85ca00bd14248dc5f0b090000000000000000000b95a07c013c9bad00b99035f49499ab00000000000000000000b3039bd6594ddee00b3f08cd603f2ed200c51d1ce90e13bb600bfb98687fcc21b300c3760e1cae4520600bf16c3698e8c93500c1a9822f9b6e28200bd19ebefc92225500bf916d7997f163200b9b452dfec0d0ab00bbf88566cf101b200b55eb9a842a456f00b3bfc3e5e86dd5300ab5107dc32bdf7b0000000000000000000bd0bd9a311e85ca00bd14248dc5f0b090000000000000000000b95a07c013c9bad00b99035f49499ab00000000000000000000b3039bd6594ddee00b3f08cd603f2ed200c51d1ce90e13bb600bfb98687fcc21b300c3760e1cae4520600bf16c3698e8c93500c1a9822f9b6e28200bd19ebefc92225500bf916d7997f163200b9b452dfec0d0ab00bbf88566cf101b200b55eb9a842a456f00b3bfc3e5e86dd5300ab5107dc32bdf7b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨475,95230,0xb93fda7f65ab7f3000000000000000000000000000000000000b5c43d5d7e9f4e6000000000000000000000000000000000000afa491cfdf48c7800c146f0516ae737400bbfa415a946884900bfadaceff56a97100bb40ad3d676b1cb00bdec16a22a50d5f00b9475e1e234700f00bbd7108b508472700b5fcbe01a14b9fd00b92f13a30c5a25600b1706bfb4c377e400affe786437e9b7c00a763b2d00af0edf000000000000000000000000000000000000b93fda7f65ab7f3000000000000000000000000000000000000b5c43d5d7e9f4e6000000000000000000000000000000000000afa491cfdf48c7800c146f0516ae737400bbfa415a946884900bfadaceff56a97100bb40ad3d676b1cb00bdec16a22a50d5f00b9475e1e234700f00bbd7108b508472700b5fcbe01a14b9fd00b92f13a30c5a25600b1706bfb4c377e400affe786437e9b7c00a763b2d00af0edf⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨585,95054,0xbd793937aa4b5d200b9244951459aeba00bbf074acfb7426a00b772b33856f42f600bb1bf9fec86bc8c00b578cb63c2c7fd600b90c686f6a8c82e00b318a8c2b0d776000b5487ed3e2c52e200ad4d6a1d87a0d9d00ad0d45ca5c391b200a341fcc8d3f2aa5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨337,101203,0xb1cca5bbeaab3f000b1dc0a9c7fe0ade00b1e626dde6cf84b00af086a600bdc5bb00af3417d64a345f600af4cfae1aa7ff3e6aa7220b28e12c6fe00a94559b42d9f77300a9b1a042b6d03eb00bb44a7b312ae94800b5b87bf5836a25c00b9902240d3507b700b505038e2b2a3e500b7a9833eca1480200b1ed0a3a5947ab800b57059ff386d6dd00af5cc5b7c534a3a00b18d53a3968d9fb00a9f3e43f7fb42aa00a94b17029f55646009fbfd43ea6953dd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,102255,0xaf0d2ee8a9f4d2a00af15721efd8abb00000000000000000000ab47663ae2fd55a00ab79bbe0103c1830000000000000000000a3d0f70b9cdfba500a5b59451d78324000b77c36104d086ba00b1fd7f098ded09a00b5d0ae44e19e5c100b12bc43488bbf3f00b3ed1d64addbcbf00af1b34335c2932d00b1b32ffe8a1309400ab9b466da81c09000af011a1cde9b6fe00a73689b02ba322800a5afe0577d36704009d183cf3018c145⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨348,102416,0xab45a77808c46d2000000000000000000000000000000000000a7af8431d5d8e2a000000000000000000000000000000000000a17c477ac0c173500b3be20439decec400af2893824350f6c00b310bb086a7a02000ad5db81289aa2a500b1230b7fb6856d800ab4d2d67b1763b900af040431348a06b00a7e44f54cf44cce00ab38d2145859e5600a347c1502a2ffa900a3010dbf9020ff2009931b3405af8e11⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,102573,0xb109d242e41c43d00ab5e45942d10d4200af445921097f4b000a99c13b57f8578200ad588bbc71d6c5400a7858e92997135200ab2ebb677dd472400a50e88f234c953600a75962f14099b5e009f314481582c80c009f13d1f8707227f009522179e479437e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,103605,0xa39f881c3092cf700a3ad510a570036700a3b65ebda8e0003009fd73986c0c80ad00a111de203228b9200a127aa4009fdb7f6a9909f828a8026a7009b22ad8c773abf3009b812cf8ccceb3100ad3f3f0dd9511a300a79e97a92a128f100ab809bddcab54e200a5e06ea0f8248fa00a9904602f8866b100a3bc89c650658c000a753f753e0730c200a1357f326e363c600a36ae6cd8eab7c8009bbb0252fe983dc009b3aed9de93b8dd0091a129f81019ef5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,104400,0x9feaf83dfd77f62009ff9d66de0862c200000000000000000009d28722b910decb009d54dab3ecfc720000000000000000000095b34c9086e470c00978f2a4a17bc97b00a976b2ca1a38bff00a3e196dd31c05c400a7c0dc221ed1a8800a315d91e7353a2100a5d3a1995f1d67600a1021954620144a00a3965c79f886740009d726fadc7ccee3009fdc614bd6eaacd0099184a43ace82c60097a3086255e855b008f0a46e4447cf0b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨312,104354,0x9d2cc71bbecf2f9000000000000000000000000000000000000998c696d8890d600000000000000000000000000000000000009368fa1f17d414200a5ba73099fdf7da00a11a99e8e0794ea00a509ab9728b16de009f477df6023e77500a317008c8d04b45009d3399334b848ba009fec1d07f9cf4420099bb603b90fc1c0009d266cf4c2856de00952f67248322be30093f9e169be7cd1b008b27aa77d10a4ec⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104347,0xa309f858213988b009d513aa5eb5d3c000a13f4673eb56cbf009b869023fadf2f1009f4e673d297b7d400996cd00304dc1a2009d22c3bf91a9c150095f889742cde94200994b5e7d39daadf00912406ecdedcf55009114ae35ed0770600870a85ffa5b4622⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104933,0x957f1b47c4010ca00958b7724a0c95ab009593b68bc7b5d8d0091af60dc9345c2d0091f430f761b918700930d8bdb7062b2700895044b0701f0d9008bf8a48332248af008d509e9f8cb43a9009f35a63f13cb0f200998714cc3fb399b009d6fd8f54cb95c00097bef8bee07358e009b7a208aa4a554d0095992cc87deab2a00993d8e7e144faae009319c526d31532b00954f08317be231e008d8615df30099a2008b63695c767d416007f02825ed313834⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105518,0x91a3efb1854bc900091b14a0dbb817cd00000000000000000008de1798fae9b728008f18a1ebf7d821a0000000000000000000851c78ec394d5e6008904319864b8d91009b52c5a5b86efe90095aa5969f3555e30099906c9151cb2f80093e528e81c93a8100979abd1b2070a930091ba7630b6ba4fd00955d147d1d5e84e008f32ce468f2c1e0009183e67d2d0dc20008993db7c446a068008369ad82512302200771fe2e1299170f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105697,0x8dd005ac17f8a330000000000000000000000000000000000008b13fb904ec6cf1000000000000000000000000000000000000811c136c3ff95fd00976f6ec9cd2e9b10091ce0efde2bc24c0095b170ba0371c730091065e25713d7990093bb3b00816ce31008ddb9c0d4372faa0091753421fc39566008b3c9e683cbd5fb008d8e34f1cde538800852fa36641ce386007b08fabc752884500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106405,0x938993c9541a55f008ded8b5f34b34650091cba3afae6dbcc008d149efa83e3332008fcbd83ee6dc3ab0089e4909305f7fa0008d6efeff1199b1400871d62934ff17b100894c49274448688007d4a25daf71aa6d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108652,0x858cbc035d2878e0085a32377bf2082d0085afd2e698f59dd00811d32c3b218eeb00817e6ed15b9f9990081ae4da473a1dee007397f1ca6dea3fe0077f2dad696e5dbf00795575a0e5665fe008f9437bbbd6ef800089f6662d10bbeee008dcab09e58bc88000890f97c9d09c1c6008bb1c029ef6a81a0085b877a2c047f67008935170f28342e90081cc8ba67273185008386f26220fd1bf00798bde45f09c1790000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111796,0x8156f0b2b231759008169cc809087b0d00000000000000000007bbcfd1ed2876f9007d37a3ce871590f00000000000000000006f3347f56ec501200750133a6a427d3d008b7ef345155571a0085d624eb597802e0089a4cb14e724bfe0083e9f4a9b64406f00877d012def1c9af0081764b178e06f0800850482eb6549f34007d6e84b92a0847b007f625428dc47af900759834fc6f922a50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114375,0x7d262b991f504ab000000000000000000000000000000000000779be2862a77d7f0000000000000000000000000000000000006b3cdbd1120240500875341cc2c37bdf00819c5d3e2e6133200856be6636919e04007fa27d0d008745300834003f46152fef007d33c33911f0b6c007fab6460f04e16d00791a45438a6aadb007b34489b12acaf20071337a92b697e940000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116341,0x831e7465e2ae058007d5990efdbe8b2600812d8dd2bfb02bf007b57504b9b21756007f024bbec9a1e6e0077e5fd26f5e7afa007b4b93e74b7307800737f83f4773eb3d0075cbfa021b4a4b600677acc18bcb0d0a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1431649982633397554427469656049342237119990094554114206028961113

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
